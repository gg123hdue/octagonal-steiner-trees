import OctLatticeSymmetry
import OctSmoothing
import OctLatticeFace
/-! Every symmetry of the octagon preserves all the smooth comparisons as well
as the Euclidean secondary objective. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Lattice
open Oct.Smooth

theorem cw_forms (x : V) :
    E 0 (cw x) = E 2 x ∧ E 1 (cw x) = E 0 x ∧
    E 2 (cw x) = E 3 x ∧ E 3 (cw x) = -E 1 x := by
  have h : r^2=2 := Real.sq_sqrt (by norm_num)
  have f := congrArg (· * x.1) h
  have g := congrArg (· * x.2) h
  simp [E,cw,u,q]
  exact ⟨by linarith only [f,g],by linarith only [f,g],
    by linarith only [f,g],by linarith only [f,g]⟩

theorem mirror_forms (x : V) :
    E 0 (mirror x) = -E 2 x ∧ E 1 (mirror x) = -E 3 x ∧
    E 2 (mirror x) = -E 0 x ∧ E 3 (mirror x) = -E 1 x := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [E,mirror] <;> ring

theorem power_expand (j : ℕ) (x : V) :
    power j x = E 0 x ^ p j + (E 1 x ^ p j + (E 2 x ^ p j + E 3 x ^ p j)) := by
  simp [power,Fin.sum_univ_succ]

variable {f : V → V}
theorem Move.smooth (h : Move f) (j : ℕ) (x : V) : G j (f x) = G j x := by
  suffices power j (f x) = power j x by rw [G,this];rfl
  induction h with
  | base => rfl
  | @rot g _ ih =>
    refine Eq.trans ?_ ih
    obtain ⟨a,b,c,d⟩ := cw_forms (g x)
    rw [power_expand,power_expand,a,b,c,d,(even_p j).neg_pow]
    ring
  | @ref g _ ih =>
    refine Eq.trans ?_ ih
    obtain ⟨a,b,c,d⟩ := mirror_forms (g x)
    rw [power_expand,power_expand,a,b,c,d]
    simp only [(even_p j).neg_pow]
    ring

theorem Move.euclidean (h : Move f) (x : V) : sqLen (f x) = sqLen x := by
  have a : dot (f x) (f x) = dot x x := by
    induction h with
    | base => rfl
    | rot _ ih => exact (cw_dot _ _).trans ih
    | ref _ ih =>
      simp only [mirror,dot,neg_mul_neg] at ih ⊢
      exact (add_comm _ _).trans ih
  simpa only [sqLen,sq,dot] using a

theorem Move.zero_eq (h : Move f) : f 0 = 0 := by
  simpa using h.sub 0 0

theorem Move.scalar (h : Move f) (a : ℝ) (x : V) : f (a • x) = a • f x := by
  induction h with
  | base => rfl
  | rot _ ih => dsimp;rw [ih,cw_smul]
  | ref _ ih =>
    dsimp only
    rw [ih]
    simp [mirror]

theorem Move.add_eq (h : Move f) (x y : V) : f (x+y) = f x + f y := by
  apply sub_eq_iff_eq_add.mp
  rw [← h.sub,add_sub_cancel_right]

theorem Move.inverse (h : Move f) :
    ∃ g, Move g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f := by
  obtain ⟨k,e,lt,u⟩ := h.frame
  have hm : Move (reflect e) := by
    cases e
    · exact .base
    · exact mirror_move
  refine ⟨fun v => reflect e (spin (8-k) v), hm.comp (spin_move _),?_,?_⟩
  · intro x
    dsimp only
    rw [u,← spin_sum,Nat.sub_add_cancel lt.le,spin_eight,reflect_twice]
  · intro x
    dsimp only
    rw [u,reflect_twice,← spin_sum,Nat.add_sub_of_le lt.le,spin_eight]

end Oct.Lattice
