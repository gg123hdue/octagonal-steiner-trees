import MotionUnitChain
import BridgeReal

/-! Exact pairwise separation and spanning cost of the same six terminals
as the equality model from the disk calculation. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Bridge.RealGeometry
open scoped Classical
namespace Oct.Motion.PlaneLift.Six

theorem b_len : N B₀ = 1 := by
  simp only [B₀,N,q]
  rw [abs_of_nonneg (by linarith [r_lo] : 0 ≤ r/4),
    abs_of_nonneg (by linarith [r_lo] : 0 ≤ 1/2+r/4),
    max_eq_right (by linarith),min_eq_left (by linarith)]
  nlinarith [r_sq]

theorem c_len : N C₀ = 1 := by
  simp only [C₀,N,q]
  rw [abs_of_nonpos (by linarith [r_lo] : -(1+r)/4 ≤ 0),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4),
    max_eq_right (by linarith [r_hi]),min_eq_left (by linarith [r_hi])]
  nlinarith [r_sq]

theorem cb_len : N (C₀-B₀) = 1 := by
  simp only [C₀,B₀,N,q,Prod.fst_sub,Prod.snd_sub]
  rw [abs_of_nonpos (by linarith [r_lo] : -(1+r)/4-r/4 ≤ 0),
    abs_of_nonpos (by linarith [r_lo] : 3/4-(1/2+r/4) ≤ 0),
    max_eq_left (by linarith [r_lo]),min_eq_right (by linarith [r_lo])]
  nlinarith [r_sq]

theorem touch {x y : V} (h : y-x=B₀ ∨ y-x=C₀ ∨ y-x=C₀-B₀) :
    Touch ⟨x⟩ ⟨y⟩ := by
  unfold Touch
  rw [dist_comm]
  change N (y-x) = 1
  rcases h with e|e|e
  · rw [e,b_len]
  · rw [e,c_len]
  · rw [e,cb_len]

theorem high {x y : V} (h : 1 ≤ y.2 - x.2) : Apart ⟨x⟩ ⟨y⟩ := by
  unfold Apart
  rw [dist_comm]
  exact h.trans ((le_abs_self _).trans (snd_le_N (y-x)))

theorem left {x y : V} (h : y.1 - x.1 ≤ -1) : Apart ⟨x⟩ ⟨y⟩ := by
  unfold Apart
  rw [dist_comm]
  exact le_trans (show 1 ≤ -(y-x).1 from by change 1 ≤ -(y.1-x.1); linarith)
    ((neg_le_abs _).trans (fst_le_N (y-x)))

def marks : List Plane :=
  [⟨0⟩,⟨B₀⟩,⟨C₀⟩,⟨C₀+B₀⟩,⟨C₀+C₀⟩,⟨C₀+C₀+B₀⟩]

theorem marks_id : marks = six.marks.map Plane.mk := rfl

theorem touching : marks.IsChain Touch := by
  simp only [marks,List.isChain_cons_cons,List.IsChain.singleton,and_true]
  refine ⟨touch (Or.inl (by abel)),touch (Or.inr (Or.inr (by abel))),
    touch (Or.inl (by abel)),touch (Or.inr (Or.inr (by abel))),touch (Or.inl (by abel))⟩

set_option maxHeartbeats 1000000 in
theorem far : marks.Pairwise Apart := by
  have a (x y : V) (h : y-x=B₀) : Apart ⟨x⟩ ⟨y⟩ := (show dist _ _ = 1 from touch (Or.inl h)).ge
  have b (x y : V) (h : y-x=C₀) : Apart ⟨x⟩ ⟨y⟩ := (show dist _ _ = 1 from touch (Or.inr (Or.inl h))).ge
  have c (x y : V) (h : y-x=C₀-B₀) : Apart ⟨x⟩ ⟨y⟩ :=
    (show dist _ _ = 1 from touch (Or.inr (Or.inr h))).ge
  simp [marks]
  repeat' apply And.intro
  all_goals first
    | solve | apply a; abel
    | solve | apply b; abel
    | solve | apply c; abel
    | solve | apply high; simp [C₀,B₀]; linarith [r_lo]
    | solve | apply left; simp [C₀,B₀]; linarith [r_lo]

def terminals := marks.toFinset

theorem card : terminals.card = 6 := by
  rw [terminals,List.toFinset_card_of_nodup (distinct far)]
  rfl

theorem price : terminalPrice terminals = 5 := by
  rw [terminals,chain_price far touching (by simp [marks])]
  norm_num [marks]

end Oct.Motion.PlaneLift.Six
