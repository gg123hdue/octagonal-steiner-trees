import OctConverging
import OctConstant

/-! At the first count with no gap, a limiting unit mesh has exact
equality. Unlike a general equality case, its proper subsets all have
a uniform separation from equality. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Margin
open Oct.Marked Oct.MST Oct.Smooth Oct.Motion
open Oct.Extremal Oct.Extremal.Numbering Finset Filter
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {m k j : ℕ} {R : ℝ}


open Oct.Lattice
open Oct.Extremal.Apex (Y root fork triple)
variable {T U : DiskAt m} {z : ℕ → ShapeAt m m} {l : ℕ → ℝ}
    {p : CoordAt m}



structure EqualityMesh (U : DiskAt m) (p : CoordAt m) (A : Flow m) (s : ℝ) (d : Lengths m)
    (home : Option (Fin (m-1)) ≃ Label U.faces) : Prop where
  first : First m
  pos : Positive U.faces (dev p)
  unit : UnitMesh U.faces (dev p)
  pure : s=0 ∨ s=1
  nonneg : ∀ e, 0 ≤ d e
  drawing : Nonempty (A.Drawing U home.toEmbedding p 0 s d)
  price : plain U.faces univ p=(m:ℝ)-1
  exact_cost : cost U.faces univ p = ∑ e, d e
  equal : cost U.faces univ p = alpha * plain U.faces univ p

namespace Converging
variable (a : Converging T U z l)
include a

theorem to_unit :
    ∃ (p : CoordAt m) (A : Flow m) (s : ℝ) (d : Lengths m)
      (home : Option (Fin (m-1)) ≃ Label U.faces), EqualityMesh U p A s d home := by
  let : IsEmpty (Fin (m-m)) := by rw [Nat.sub_self]; infer_instance
  obtain ⟨p,L,hp,hl⟩ := a.compact
  have lp := a.pos hl
  obtain ⟨vp,u,r⟩ := U.unit_limit along_id hp hl lp
    (a.ev.mono fun _ h => h.cells) (a.ev.mono fun _ h => h.positive)
  obtain ⟨A,s,d,pure,nn,tot,⟨drawing⟩⟩ := Layout.drawing_limit U (fun _ => T) z vp hp
    (a.ev.mono fun _ h => ⟨h.drawn,h.length,h.pure,h.forward⟩)
  obtain ⟨nn',tot'⟩ := Tree.scale_budget L⁻¹ (inv_pos.mpr lp).le nn tot
  let D := drawing.scale L⁻¹
  have c : 0 ≤ s ∧ s ≤ 1 := by rcases pure with e|e <;> simp [e]
  have upper := drawing_cost (home:=Layout.allLabels U) D c.1 c.2 nn'
  rw [tot'] at upper
  let q := L⁻¹ • p
  have price := priced_unit U (by have := a.base.three;omega) (p:=q) u
  have limit : L⁻¹ ≤ alpha * plain U.faces univ q := by
    rw [price]
    apply (inv_le_iff_one_le_mul₀ lp).mpr
    have b := a.bound hl
    linarith only [b]
  have lower : alpha * plain U.faces univ q ≤ cost U.faces univ q :=
    Oct.marked_disk U.polygon (r.valid U.polygon) univ
  have eq : cost U.faces univ q = L⁻¹ := upper.antisymm (limit.trans lower)
  exact ⟨q,A,s,_,Layout.allLabels U,a.base,r,u,pure,nn',⟨D⟩,price,
    eq.trans tot'.symm,(upper.trans limit).antisymm lower⟩
end Converging

namespace EqualityMesh

theorem three {U : DiskAt 3} {p : CoordAt 3} {A : Y} {s : ℝ}
    {d : Fin 2 ⊕ Fin 1 → ℝ} {home : Option (Fin 2) ≃ Label U.faces}
    (h : EqualityMesh U p A s d home) : False := by
  let f := fun i => (home i).val
  have inj : Function.Injective f := fun _ _ e => home.injective (Subtype.ext e)
  have tri : UnitTri (p (f (some 0))-p (f none)) (p (f (some 1))-p (f none)) :=
    h.unit.tri (triple U (inj.ne (by decide : none≠some (0 : Fin 2)))
      (inj.ne (by decide : none≠some (1 : Fin 2)))
      (inj.ne (by decide : some (0 : Fin 2)≠some 1)))
  obtain ⟨D⟩ := h.drawing
  let c := fun i => U.coords p (D.lift i)
  let y := c (some (.inr 0))
  have term (i : Option (Fin 2)) : c (i.map Sum.inl) = p (f i) := by
    unfold c
    rw [D.mark]
    exact U.at_coords p (f i)
  have edge (i : Fin 2 ⊕ Fin 1) : N (c (some i) - c (A.parent i)) = d i := by
    have bound : 0 ≤ s ∧ s ≤ 1 := by rcases h.pure with rfl|rfl <;> simp
    unfold c
    rw [D.developed,D.developed,add_sub_add_left_eq_sub,A.difference]
    exact edge_charge bound.1 bound.2 _ (h.nonneg _)
  have start : N (y-p (f none)) = d (.inr 0) := by
    have r0 : A.parent (.inr 0) = none := by
      rw [Tree.parent,← root A,Equiv.symm_apply_apply];rfl
    rw [← term]
    have k := edge (.inr 0)
    rw [r0] at k
    exact k
  have other (i : Fin 2) : N (p (f (some i))-y) = d (.inl i) := by
    have k := edge (.inl i)
    rw [fork] at k
    rw [←term]
    exact k
  have gt := tri.tripod_strict (y-p (f none))
  rw [start,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,other,other] at gt
  have lt := h.equal
  rw [h.exact_cost,h.price] at lt
  change (∑ i : Fin 2 ⊕ Fin 1, d i) = _ at lt
  rw [Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_one] at lt
  unfold alpha at lt
  norm_num at lt
  linarith only [gt,lt]

theorem four {U : DiskAt m} {p : CoordAt m} {A : Flow m} {s : ℝ} {d : Lengths m}
    {home : Option (Fin (m-1)) ≃ Label U.faces} (h : EqualityMesh U p A s d home) : 4 ≤ m := by
  have a := h.first.three
  by_contra! lt
  have e : m=3 := by omega
  subst m
  exact three h


end EqualityMesh
end Oct.Margin
