import OctSwitchPieces

/-! Attach any chosen six-site middle between consecutive fixed pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Oct.Switch
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset
open scoped Classical

def pair := rect 0 2 ∪ rect 1 0
def fixed := [I 0 2,I 1 0]
def bridge : Bool → Finset Grid
  | false => rect 2 2
  | true => tilt 3 2
def middle : Bool → Block
  | false => I 2 2
  | true => J 3 2

theorem plan_fixed : Plan pair fixed :=
  .join (plan_I 0 2) (plan_I 1 0) (i := (1,2)) (by decide)
theorem plan_head (b : Bool) : Plan (pair ∪ bridge b) (fixed ++ [middle b]) := by
  cases b
  · exact .join plan_fixed (plan_I 2 2) (i := (2,2)) (by decide)
  exact .join plan_fixed (plan_J 3 2) (i := (1,4)) (by decide)

def board : ℕ → Finset Grid
  | 0 => pair
  | k+1 => (pair ∪ bridge false) ∪ (board k).image τ
def pattern : List Bool → List Block
  | [] => fixed
  | b::l => (fixed ++ [middle b]) ++ (pattern l).map T.after

theorem pair_sub (k : ℕ) : pair ⊆ board k := by
  cases k <;> simp [board]

theorem board_bounds (k : ℕ) (i : Grid) (m : i ∈ board k) :
    2 ≤ rank i ∧ (rank i ≤ 6 → i ∈ pair) := by
  have hp : ∀ i ∈ pair, 2 ≤ rank i := by decide
  have hb : ∀ i ∈ bridge false, 6 ≤ rank i ∧ (rank i ≤ 6 → i ∈ pair) := by decide
  induction k generalizing i with
  | zero => exact ⟨hp _ m,fun _ => m⟩
  | succ k ih =>
    rw [board,mem_union,mem_union] at m
    rcases m with (a|a)|a
    · exact ⟨hp _ a,fun _ => a⟩
    · exact ⟨by have := (hb i a).1;omega,(hb i a).2⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    have := (ih j hj).1
    rw [rank_step]
    omega

theorem board_step (b : Bool) (k : ℕ) :
    board (k+1) = pair ∪ bridge b ∪ (board k).image τ := by
  have eq : pair ∪ bridge false ∪ pair.image τ = pair ∪ bridge b ∪ pair.image τ := by
    cases b <;> decide
  have sub := image_subset_image (f := τ) (pair_sub k)
  rw [board,← union_eq_right.mpr sub,← union_assoc,eq,union_assoc,union_eq_right.mpr sub]

theorem head_inter (b : Bool) (k : ℕ) :
    (pair ∪ bridge b) ∩ (board k).image τ = (pair ∪ bridge b) ∩ pair.image τ := by
  have small : ∀ i ∈ pair ∪ bridge b, rank i ≤ 10 := by cases b <;> decide
  refine Subset.antisymm ?_ (inter_subset_inter (Subset.refl _) (image_subset_image (pair_sub k)))
  intro i hi
  obtain ⟨u,v⟩ := mem_inter.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp v
  have m := small _ u
  rw [rank_step] at m
  exact mem_inter.mpr ⟨u,mem_image_of_mem _ ((board_bounds k j hj).2 (by omega))⟩

theorem plan_pattern (l : List Bool) : Plan (board l.length) (pattern l) := by
  induction l with
  | nil => exact plan_fixed
  | cons b l ih =>
    rw [List.length_cons,board_step b,pattern]
    refine .join (plan_head b) ih.move (i := if b then (4,2) else (3,4)) ?_
    rw [head_inter]
    cases b <;> decide

theorem pattern_length (l : List Bool) : (pattern l).length = 3*l.length+2 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [pattern,fixed,ih];omega

def terminals (k : ℕ) := (board k).image pt
theorem board_size (k : ℕ) : (terminals k).card = 15*k+11 := by
  obtain ⟨A,lay⟩ := (plan_pattern (List.replicate k false)).packet.1
  rw [List.length_replicate] at lay
  rw [terminals,lay.size.2,pattern_length,List.length_replicate]
  omega

theorem board_exact (k : ℕ) : Exact (terminals k) := by
  obtain ⟨A,lay⟩ := (plan_pattern (List.replicate k false)).packet.1
  rw [List.length_replicate] at lay
  exact lay.equality

end Oct.Switch

#print axioms Oct.Switch.plan_pattern
#print axioms Oct.Switch.board_size
#print axioms Oct.Switch.board_exact
