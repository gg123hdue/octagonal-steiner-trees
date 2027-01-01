import OctLatticeSectorSplit
import OctLatticeGermData
import OctSixInfo

/-!
The two selected projected contacts are actual bottleneck-tight contacts of the original weak polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly
namespace Sector

open Bridge.Rooted
open Motion (Colour ray XY)
open FixedType (factor factor_pos)

variable {M J Z : Type} [DecidableEq Z] {T : Topology M J} {τ : Colour ≃ Colour}
    {e : M ⊕ J} {j : J} {x : Node M J} {m : Option M}
    {a₁ a₂ a₃ : Limb M J} {A : Motion.Mesh Z} {a : Option M ↪ Z}
    {p : Z → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
    {P Q : Part A M}

open FixedType.Barrier (SixInfo)
open FixedType (scale_bottle bott_idx)
open Motion.Tilt (base)

variable [Fintype M] [Fintype J] [Fintype Z]

abbrev BlockInfo (f : Component T A a p t l g m x a₁ P) :=
  SixInfo P.tree A f.labels (P.focus a m p) t (P.weight⁻¹ • P.len) (P.align m g)

omit [Fintype J] [Fintype Z] in
theorem useful (f : Component T A a p t l g m x a₁ P) (b : BlockInfo f) : Modelled P t :=
  b.rigid

omit [Fintype J] in
theorem component_tight (f : Component T A a p t l g m x a₁ P) (b : BlockInfo f)
    (i : P.I) (h : N (p (a (P.name i)) - p (a m)) = scale P) :
    Germ.Tight p (A.idx (a m)) (A.idx (a (P.name i))) := by
  have q := P.focus_dilate a m p
  have k := f.positive
  have v : N (P.focus a m p (f.labels (some i)) - P.focus a m p (f.labels none)) =
      (factor P.I)⁻¹ := by
    change N (P.weight⁻¹ • (p (a (P.name i)) - p (a m)) -
      P.weight⁻¹ • (p (a m) - p (a m))) = _
    rw [sub_self,smul_zero,sub_zero,N_smul,abs_of_pos (inv_pos.mpr k),h,scale,
      inv_mul_cancel_left₀ k.ne']

  have c := b.intrinsic (some i) none v
  rw [base,cut_scale_oct A (inv_pos.mpr k) q] at c
  have cost : base A p (a (P.name i)) (a m) = scale P :=
    by rw [scale,← c,mul_inv_cancel_left₀ k.ne']; rfl
  have r := b.level_all (some i) none (by simp)
  have low := scale_bottle (inv_pos.mpr k) q A (f.labels (some i)) (f.labels none)
  rw [r] at low
  have e : scale P ≤ MST.bottle (base A p) (a (P.name i)) (a m) :=
    (le_inv_mul_iff₀ k).mp low
  have good : 0 < N (p (a (P.name i)) - p (a m)) := h.symm ▸ scale_pos f
  refine ⟨good,cost.trans h.symm,?_⟩
  change MST.bottle (labelDist A.faces (Extremal.dev p))
    (A.idx (a (P.name i))) (A.idx (a m)) = _
  rw [bott_idx]
  change MST.bottle (base A p) (a (P.name i)) (a m) = N (p (a (P.name i)) - p (a m))
  rw [h]
  exact le_antisymm ((MST.bottle_edge (show 0 ≤ base A p (a (P.name i)) (a m) from
    (scale_pos f).le.trans_eq cost.symm)).trans_eq cost) e

theorem apex_pair (h : Frozen T A a p t l g) (d : separated A p g)
    (s : SplitAt T τ A a p t l g m e j a₁ a₂ a₃ P Q) (f : BlockInfo s.first)
    (k : BlockInfo s.second) :
    ∃ i : P.I, ∃ b : Q.I, Chosen A p (a m) (a (P.name i)) (a (Q.name b))
      (g a₁.root) (g a₂.root) (scale P) (scale Q) ∧
      Germ.Tight p (A.idx (a m)) (A.idx (a (P.name i))) ∧
      Germ.Tight p (A.idx (a m)) (A.idx (a (Q.name b))) ∧
      Germ.bott p (A.idx (a (P.name i))) (A.idx (a (Q.name b))) = max (scale P) (scale Q) := by
  obtain ⟨i,b,c⟩ := selected h d s f.rigid k.rigid
  have t := component_tight s.first f i c.left
  have w := component_tight s.second k b c.right
  refine ⟨i,b,c,t,w,?_⟩
  have left : Bridge.Rooted.between A p a (P.name i) m = scale P := t.exact.trans c.left
  have right : Bridge.Rooted.between A p a (Q.name b) m = scale Q := w.exact.trans c.right
  have swap : Bridge.Rooted.between A p a m (Q.name b) = Bridge.Rooted.between A p a (Q.name b) m :=
    MST.bottle_symm (d:=labelDist A.faces (Extremal.dev p))
      (fun i j => (A.polygon.travel (Extremal.dev p)).sym _ _) _ _
  exact (s.contacts i b).trans (by rw [left,swap,right])

end Sector

end Assembly

end
end Oct.Lattice
