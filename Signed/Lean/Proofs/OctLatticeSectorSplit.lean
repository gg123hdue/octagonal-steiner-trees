import OctLatticeSectorScale

/-!
Simultaneous contacts in the directions and scales of the original weak disk.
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

theorem Cone.resize {a b x : V} (h : Cone a b x)
    {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) :
    Cone (c • a) (d • b) (r • x) := by
  obtain ⟨s,t,m,n,rfl⟩ := h
  exact ⟨r*s/c,r*t/d,div_pos (mul_pos hr m) hc,div_pos (mul_pos hr n) hd,
    by rw [smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ hd.ne']⟩

variable [Fintype M] [Fintype J]

structure Chosen (A : Motion.Mesh Z) (p : Z → XY) (z i k : Z)
    (x y : A.Pt) (c d : ℝ) : Prop where
  left : N (p i - p z) = c
  right : N (p k - p z) = d
  first : Cone (A.coords p x - p z) (A.coords p y - p z) (p i - p z)
  second : Cone (A.coords p x - p z) (A.coords p y - p z) (p k - p z)
  area : det (A.coords p x - p z) (A.coords p y - p z) ≠ 0
  gap : N (p i - p k) < max c d

theorem selected (h : Frozen T A a p t l g) (d : separated A p g)
    (s : SplitAt T τ A a p t l g m e j a₁ a₂ a₃ P Q)
    (f : Modelled P t) (k : Modelled Q t) :
    ∃ i : P.I, ∃ b : Q.I, Chosen A p (a m) (a (P.name i)) (a (Q.name b))
      (g a₁.root) (g a₂.root) (scale P) (scale Q) := by
  obtain ⟨i,b,w⟩ := simultaneous f k (lengths_pos s.first f) (lengths_pos s.second k)
    s.exits.1 s.exits.2
  have hp := scale_pos s.first
  have hq := scale_pos s.second
  have v := mark_vector s.first h d i
  have z := mark_vector s.second h d b
  refine ⟨i,b,?_,?_,?_,?_,?_,?_⟩
  · rw [v,N_smul,abs_of_pos hp,w.left,mul_one]
  · rw [z,N_smul,abs_of_pos hq,w.right,mul_one]
  · rw [tip_vector s.first h,tip_vector s.second h,v]
    exact w.first.resize s.first.initial s.second.initial hp
  · rw [tip_vector s.first h,tip_vector s.second h,z]
    exact w.second.resize s.first.initial s.second.initial hq
  · rw [tip_vector s.first h,tip_vector s.second h,start,start,←mul_smul,←mul_smul]
    have det_mul (a b : ℝ) (v z : V) : det (a • v) (b • z) = a*b*det v z := by
      simp [det]
      ring
    rw [det_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero s.first.initial.ne' (P.tree.sgn_ne_zero _))
      (mul_ne_zero s.second.initial.ne' (Q.tree.sgn_ne_zero _)))
      (Motion.ray_transverse h.lo h.hi _ _ s.exits.2)
  · rw [show p (a (P.name i)) - p (a (Q.name b)) =
        (p (a (P.name i)) - p (a m)) - (p (a (Q.name b)) - p (a m)) by abel,v,z]
    exact w.gap hp hq

end Sector

end Assembly

end
end Oct.Lattice
