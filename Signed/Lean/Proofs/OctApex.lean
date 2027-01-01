import OctBudget
import BridgeMinimum
/-! Global extremality passes to the new unit mesh, even though the
original triangulation in the maximizing argument may flatten. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.Motion Oct.Lattice Numbering Finset Filter
open scoped Topology Classical

variable {m j : ℕ} {R L : ℝ}

variable {T U : DiskAt m} {z : ℕ → ShapeAt m m} {l : ℕ → ℝ}
    {p : CoordAt m}

abbrev Flow (m : ℕ) := Tree (Fin (m-1)) (Fin (m-2))
abbrev Lengths (m : ℕ) := Fin (m-1) ⊕ Fin (m-2) → ℝ

open Oct.Bridge.Rooted (Optimum)

structure Apex (U : DiskAt m) (p : CoordAt m) (A : Flow m) (s : ℝ) (d : Lengths m)
    (home : Option (Fin (m-1)) ≃ Label U.faces) : Prop where
  first : Least m
  pos : Positive U.faces (dev p)
  unit : UnitMesh U.faces (dev p)
  pure : s=0 ∨ s=1
  nonneg : ∀ e, 0 ≤ d e
  drawing : Nonempty (A.Drawing U home.toEmbedding p 0 s d)
  price : plain U.faces univ p=(m:ℝ)-1
  exact_cost : cost U.faces univ p = ∑ e, d e
  bad : cost U.faces univ p < alpha * plain U.faces univ p
  optimal : Optimum U p

namespace Sequence
variable (a : Sequence R T U z l)
include a

theorem best (hl : Tendsto l commonLimit (𝓝 L)) (v : Valid U.faces (dev p))
    (u : UnitMesh U.faces (dev p)) (max : cost U.faces univ p ≤ L⁻¹) :
    cost U.faces univ p = L⁻¹ ∧
      cost U.faces univ p < alpha * plain U.faces univ p ∧ Optimum U p := by
  obtain ⟨j,h,_⟩ := a.ev.exists
  have many := h.first.three
  have mp : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<m by omega))
  have lp := a.pos hl
  have px := priced_unit U (by omega) u
  have low : L⁻¹ ≤ cost U.faces univ p := by
    have d := a.compare hl v
    rw [px,mul_assoc] at d
    apply (inv_le_iff_one_le_mul₀ lp).mpr
    apply le_of_mul_le_mul_left _ mp
    rwa [mul_one,mul_comm _ L]
  have full := max.antisymm low
  refine ⟨full,?_,Bridge.Rooted.Optimum.of_valid ?_⟩
  · rw [px,full]
    apply (inv_lt_iff_one_lt_mul₀ lp).mpr
    have h := a.bound hl
    linarith only [h]
  · intro y vy
    rw [px,full]
    calc
      _ ≤ L⁻¹ * (((m:ℝ)-1)*L * cost U.faces univ y) :=
        mul_le_mul_of_nonneg_left (a.compare hl vy) (inv_pos.mpr lp).le
      _ = _ := by field_simp

theorem apex :
    ∃ (p : CoordAt m) (A : Flow m) (s : ℝ) (d : Lengths m)
      (home : Option (Fin (m-1)) ≃ Label U.faces), Apex U p A s d home := by
  let : IsEmpty (Fin (m-m)) := by rw [Nat.sub_self]; infer_instance
  obtain ⟨p,L,hp,hl⟩ := a.compact
  have lp := a.pos hl
  obtain ⟨vp,u,r⟩ := U.unit_limit along_id hp hl lp
    (a.ev.mono fun _ h => h.2.cells) (a.ev.mono fun _ h => h.2.positive)
  obtain ⟨A,s,d,pure,nn,tot,⟨drawing⟩⟩ := Layout.drawing_limit U (fun _ => T) z vp hp
    (a.ev.mono fun _ h => ⟨h.2.drawn,h.2.length,h.2.pure,h.2.forward⟩)
  obtain ⟨nn',tot'⟩ := Tree.scale_budget L⁻¹ (inv_pos.mpr lp).le nn tot
  let D := drawing.scale L⁻¹
  have c : 0 ≤ s ∧ s ≤ 1 := by rcases pure with e|e <;> simp [e]
  have upper := drawing_cost (home:=Layout.allLabels U) D c.1 c.2 nn'
  rw [tot'] at upper
  obtain ⟨e,b,o⟩ := a.best hl (r.valid U.polygon) u upper
  obtain ⟨j,h,_⟩ := a.ev.exists
  exact ⟨_,A,s,_,Layout.allLabels U,h.first,r,u,pure,nn',⟨D⟩,
    priced_unit U (by have := h.first.three;omega) u,e.trans tot'.symm,b,o⟩

end Sequence
end Oct.Extremal
