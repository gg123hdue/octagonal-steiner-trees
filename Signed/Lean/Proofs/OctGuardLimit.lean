import OctGuardBan

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [Fintype J] [Fintype V]

theorem norm_limit (h : Limit A T p (markedHome T a) Y 0 s l)
    (pos : 0 < ∑ e, l e) (budget : (∑ e, l e) ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    Separate A T a (resite p 0 (∑ e, l e)⁻¹) s ((∑ e, l e)⁻¹ • l) Y := by
  have good := (h.uncollapsed (by rw [home_eq];exact budget)).2
  have a₀ := initial (a:=a) (h.pos.valid T.polygon) h.labels h.placed h.strands
    h.lo h.hi h.nonneg pos budget
  exact a₀.separate (fixed_resite h.labels h.placed h.strands _)
    (fun i => mul_pos (inv_pos.mpr pos) (good _))

theorem signed_large {n : ℕ} (low : 6 ≤ n) (nc : NoCollision n) :
    SignedCase (n+1) := by
  intro M J V dv fv dm dj fm fj T a p A s l Y many count h pos level
  rw [←Nat.succ.inj count] at nc
  exact (ban (by omega) nc (norm_limit h pos level)).elim

theorem signed_through_ten {n : ℕ} (low : 6 ≤ n) (high : n ≤ 10) : SignedCase n := by
  rcases low.eq_or_lt with e|lt
  · rw [←e];exact signed_six
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact signed_large (by omega) (through_ten (by omega))

end Oct.FixedType.Barrier