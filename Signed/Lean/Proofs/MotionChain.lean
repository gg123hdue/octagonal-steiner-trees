import MotionConvex
import Mathlib.Order.Zorn

/-! A selected geodesic as a maximal chain of compatible points.
This construction permits a prescribed straight chord on a common
face and does not require uniqueness of all minimizing lifts from a
boundary label. -/

set_option autoImplicit false
noncomputable section
open Oct.Smooth
namespace Oct.Motion.Surface
variable {X V : Type} [TopologicalSpace X] {n : ℕ}
  (s : Surface X V n) {a b x y z : X}

def Compatible (a x y : X) : Prop := s.d x y = |s.d a x - s.d a y|

theorem compat_rev (h : s.Compatible a x y) : s.Compatible a y x := by
  unfold Compatible
  rw [s.sym y x,abs_sub_comm]
  exact h

theorem compat_refl (a x : X) : s.Compatible a x x := by simp [Compatible,s.diag]

theorem chord_value (pos : 0 < s.d a b) (h : s.Straight a b) (hx : s.On a b x)
    (hy : s.On a b y) : G n (s.p x - s.p y) = |s.d a x - s.d a y| := by
  rw [← sub_sub_sub_cancel_right (s.p x) (s.p y) (s.p a),
    s.coordinate pos h hx, s.coordinate pos h hy, ← sub_smul, ← sub_div,
    G_smul, abs_div, abs_of_pos pos, Oct.Rounded.G_sub_comm n (s.p b) (s.p a),
    h, div_mul_cancel₀ _ pos.ne']

structure Trace (a b : X) (C : Set X) : Prop where
  left : a ∈ C
  right : b ∈ C
  onLine : ∀ x ∈ C, s.On a b x
  along : ∀ x ∈ C, ∀ y ∈ C, s.Compatible a x y
  full : ∀ x, s.On a b x → (∀ y ∈ C, s.Compatible a x y) → x ∈ C

theorem trace_exists {S : Set X} (left : a ∈ S) (right : b ∈ S)
    (onLine : ∀ x ∈ S, s.On a b x)
    (along : ∀ x ∈ S, ∀ y ∈ S, s.Compatible a x y) :
    ∃ C, S ⊆ C ∧ s.Trace a b C := by
  let R := fun x y : X => s.On a b x ∧ s.On a b y ∧ s.Compatible a x y
  have hs : IsChain R S := fun x hx y hy _ =>
    Or.inl ⟨onLine x hx,onLine y hy,along x hx y hy⟩
  obtain ⟨C,hc,sub⟩ := hs.exists_maxChain
  have member (x : X) (hx : x ∈ C) : s.On a b x := by
    by_cases h : x = a
    · exact h.symm ▸ onLine a left
    exact (hc.1 hx (sub left) h).elim (fun k => k.1) (fun k => k.2.1)
  refine ⟨C,sub,sub left,sub right,member,?_,?_⟩
  · intro x hx y hy
    rcases eq_or_ne x y with e|e
    · subst y; exact s.compat_refl a x
    exact (hc.1 hx hy e).elim (fun k => k.2.2) (fun k => s.compat_rev k.2.2)
  · intro x hx h
    have ins : IsChain R (insert x C) :=
      hc.1.insert fun y hy _ => Or.inl ⟨hx,member y hy,h y hy⟩
    exact (hc.2 ins (Set.subset_insert x C)).symm ▸ Set.mem_insert x C

theorem before_compatible (h : s.On x y z) (a₁ : s.Compatible a x y)
    (a₂ : s.Compatible a b x) (xy : s.d a x ≤ s.d a y)
    (bx : s.d a b ≤ s.d a x) : s.Compatible a b z := by
  unfold Compatible at *
  unfold On at h
  rw [abs_of_nonpos (sub_nonpos.mpr xy)] at a₁
  rw [abs_of_nonpos (sub_nonpos.mpr bx)] at a₂
  have le : s.d a x ≤ s.d a z := by linarith [s.tri a z y, s.nonneg x z]
  rw [abs_of_nonpos (sub_nonpos.mpr (bx.trans le))]
  linarith [s.tri a z y,s.tri a b z,s.tri b x z]

theorem after_compatible (h : s.On x y z) (a₁ : s.Compatible a x y)
    (a₂ : s.Compatible a y b) (xy : s.d a x ≤ s.d a y)
    (yb : s.d a y ≤ s.d a b) : s.Compatible a z b := by
  unfold Compatible at *
  unfold On at h
  rw [abs_of_nonpos (sub_nonpos.mpr xy)] at a₁
  rw [abs_of_nonpos (sub_nonpos.mpr yb)] at a₂
  have le : s.d a z ≤ s.d a y := by linarith [s.tri a x z, s.nonneg z y]
  rw [abs_of_nonpos (sub_nonpos.mpr (le.trans yb))]
  linarith [s.tri a x z,s.tri a z b,s.tri z y b]

namespace Trace
variable {s} {C : Set X} (h : s.Trace a b C)

include h in
theorem closed : IsClosed C := by
  have eq : C = {x | s.On a b x} ∩ ⋂ y ∈ C, {x | s.Compatible a y x} := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun hx => ⟨h.onLine x hx,fun y hy => h.along y hy x hx⟩,
      fun k => h.full x k.1 (fun y hy => s.compat_rev (k.2 y hy))⟩
  rw [eq]
  exact (s.on_closed _ _).inter (isClosed_biInter (fun y _ =>
    isClosed_eq (s.continuous y) (continuous_const.sub (s.continuous a)).abs))

include h in
theorem injective : Set.InjOn (s.d a) C := by
  intro x hx y hy eq
  have e := h.along x hx y hy
  unfold Compatible at e
  rw [eq,sub_self,abs_zero] at e
  exact (s.zero _ _).mp e

include h in
theorem dev_inj (pos : 0 < s.d a b) (st : s.Straight a b) : Set.InjOn s.p C := by
  intro x hx y hy eq
  have t := s.chord_value pos st (h.onLine _ hx) (h.onLine _ hy)
  have k := h.along x hx y hy
  unfold Compatible at k
  rw [eq,sub_self,G_zero,← k] at t
  exact (s.zero _ _).mp t.symm

end Trace
end Oct.Motion.Surface
