import MotionSector

/-! Orientation of one cut on a second selected equal-length arc.
A common endpoint is allowed. Opposite open signs would give a second
meeting away from all labels. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion

namespace Surface
variable {X V : Type} [TopologicalSpace X] [CompactSpace X] {n : ℕ}
  (s : Surface X V n) {a b c d : V} {m : X}

theorem active_match (free : s.Interior m) (u : s.Active a b) (v : s.Active c d)
    (eq : s.cost a b = s.cost c d)
    (p : s.On (s.label a) (s.label b) m) (q : s.On (s.label c) (s.label d) m)
    (ab : a ≠ b) (cd : c ≠ d) : Pair a b c d := by
  by_cases ac : a = c
  · subst c
    exact Or.inl ⟨rfl,(s.shared_hit free u v eq p q ab cd).symm⟩
  by_cases ad : a = d
  · subst d
    have rev : s.cost a b = s.cost a c := eq.trans (s.sym _ _)
    exact Or.inr ⟨(s.shared_hit free u (s.symmetric_active v) rev p (s.reverse_on q) ab cd.symm).symm,rfl⟩
  by_cases bc : b = c
  · subst c
    have rev : s.cost b a = s.cost b d := (s.sym _ _).trans eq
    exact Or.inr ⟨rfl,(s.shared_hit free (s.symmetric_active u) v rev (s.reverse_on p) q ab.symm cd).symm⟩
  by_cases bd : b = d
  · subst d
    have rev : s.cost b a = s.cost b c := ((s.sym _ _).trans eq).trans (s.sym _ _)
    exact Or.inl ⟨(s.shared_hit free (s.symmetric_active u) (s.symmetric_active v) rev
      (s.reverse_on p) (s.reverse_on q) ab.symm cd.symm).symm,rfl⟩
  exact (s.disjoint ab cd ac ad bc bd u v p q).elim

end Surface

namespace Mesh.Cycle.Wall
variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {a b c d : V} {x : T.Pt}
  (w : o.Wall n p hp a b) (v : o.Wall n p hp c d)

theorem clean (hx : x ∈ w.path) (l : x ≠ T.atLabel a) (r : x ≠ T.atLabel b) :
    (T.surface n p hp).Interior x := by
  intro i e
  have h := w.trace.onLine _ hx
  change x = T.atLabel i at e
  rw [e] at h
  rcases (T.surface n p hp).clear_if_active w.active i h with u|u
  · exact l (e.trans u)
  · exact r (e.trans u)

theorem separated (eq : T.delta n p a b = T.delta n p c d)
    (diff : ¬Pair a b c d) (hx : x ∈ v.path) (l : x ≠ T.atLabel c) (r : x ≠ T.atLabel d) :
    T.sweep w.w x ≠ 0 := by
  intro h
  exact diff ((T.surface n p hp).active_match (v.clean hx l r) w.active v.active eq
    (w.trace.onLine _ (w.contained _ h)) (v.trace.onLine _ hx) w.distinct v.distinct)

theorem sign_at (eq : T.delta n p a b = T.delta n p c d)
    {k : V} (endpt : k = c ∨ k = d) (σ : ℝ) (pos : 0 < σ * w.w k)
    (hx : x ∈ v.path) (l : x ≠ T.atLabel c) (r : x ≠ T.atLabel d) :
    0 < σ * T.sweep w.w x := by
  have diff : ¬Pair a b c d := by
    intro e
    have t : k = a ∨ k = b := by unfold Pair at e; grind
    rcases t with u|u
    · rw [u,w.left,mul_zero] at pos; exact lt_irrefl _ pos
    · rw [u,w.right,mul_zero] at pos; exact lt_irrefl _ pos
  have ne := mul_ne_zero (left_ne_zero_of_mul pos.ne') (w.separated v eq diff hx l r)
  by_contra! bad
  let F := fun x => σ * T.sweep w.w x
  have mem : T.atLabel k ∈ v.path :=
    endpt.elim (fun e => e.symm ▸ v.trace.left) (fun e => e.symm ▸ v.trace.right)
  have h : 0 < F (T.atLabel k) := by unfold F;rw [T.sweep_label];exact pos
  obtain ⟨y,hy,zero,left,right⟩ := v.trace.cut F
    (continuous_const.mul (T.sweep_cont w.w)) hx mem (lt_of_le_of_ne bad ne) h
  exact (mul_ne_zero (left_ne_zero_of_mul pos.ne') (w.separated v eq diff hy left right)) zero

theorem positive_at (eq : T.delta n p a b = T.delta n p c d)
    {k : V} (endpt : k = c ∨ k = d) (pos : 0 < w.w k)
    (hx : x ∈ v.path) (l : x ≠ T.atLabel c) (r : x ≠ T.atLabel d) :
    0 < T.sweep w.w x := by
  simpa using w.sign_at v eq endpt 1 (by simpa using pos) hx l r

theorem negative_at (eq : T.delta n p a b = T.delta n p c d)
    {k : V} (endpt : k = c ∨ k = d) (neg : w.w k < 0)
    (hx : x ∈ v.path) (l : x ≠ T.atLabel c) (r : x ≠ T.atLabel d) :
    T.sweep w.w x < 0 := by
  simpa using w.sign_at v eq endpt (-1) (by simpa using neg) hx l r

end Mesh.Cycle.Wall
end Oct.Motion
