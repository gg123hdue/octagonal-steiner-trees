import MotionSixRods

/-! The sharp constant in the usual plane convention. The upper bound
and the six-terminal example are unconditional. The lower bound is isolated
as the nonexistence of a least-cardinality valid-disk obstruction. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Extremal Finset
open scoped Classical
namespace Oct.Motion.PlaneLift

theorem terminal_positive (s : Finset Plane) : 0 < terminalPrice s ↔ 2 ≤ s.card := by
  suffices ∀ (A : Finset Plane) (w : ℝ), TreeCost dist A w → (0 < w ↔ 2 ≤ A.card) from
    this s _ (terminal_minimum s).1
  intro A w t
  cases t with
  | nil => simp
  | point x => simp
  | @edge a x y u t fresh hy =>
    obtain ⟨K,_,c⟩ := tree_network t
    have u0 := (travel.nonneg K).trans_eq c
    have d : 0 < dist x y := dist_pos.mpr (by rintro rfl; contradiction)
    have b : 0 < a.card := card_pos.mpr ⟨_,hy⟩
    rw [card_insert_of_notMem fresh]
    exact iff_of_true (add_pos_of_pos_of_nonneg d u0) (by omega)

/-- All ratios of finite terminal sets with at least two distinct points. -/
def ratios : Set ℝ :=
  {z | ∃ s : Finset Plane, 2 ≤ s.card ∧ steiner dist s / terminalPrice s = z}

theorem witness :
    Six.terminals.card = 6 ∧ terminalPrice Six.terminals = 5 ∧
    Network Six.terminals Six.rods ∧ weight dist Six.rods = (7+Real.sqrt 2)/2 ∧
    steiner dist Six.terminals / terminalPrice Six.terminals ≤ (7+Real.sqrt 2)/10 := by
  refine ⟨Six.card,Six.price,Six.network,?_,?_⟩
  · rw [Six.cost,Oct.alpha]
    unfold Lattice.r
    ring
  · exact (div_le_iff₀ (by rw [Six.price];norm_num)).mpr Six.upper

theorem ratio_upper {a : ℝ}
    (h : ∀ s : Finset Plane, a * terminalPrice s ≤ steiner dist s) :
    a ≤ (7+Real.sqrt 2)/10 := by
  have p : 0 < terminalPrice Six.terminals := by rw [Six.price];norm_num
  exact ((le_div_iff₀ p).mpr (h _)).trans witness.2.2.2.2

theorem exact_six (h : ∀ m, ¬Least m) :
    steiner dist Six.terminals = (7+Real.sqrt 2)/2 := by
  rw [← witness.2.2.2.1]
  exact le_antisymm (steiner_le travel Six.network) (by
    rw [Six.cost,← Six.price]
    exact plane_of_no_least h _)

theorem sharp (h : ∀ m, ¬Least m) :
    IsLeast ratios ((7+Real.sqrt 2)/10) := by
  constructor
  · refine ⟨Six.terminals,by rw [Six.card];decide,?_⟩
    rw [Six.price,exact_six h]
    ring
  · rintro z ⟨s,hs,rfl⟩
    exact (le_div_iff₀ ((terminal_positive s).mpr hs)).mpr (plane_of_no_least h s)

theorem best_constant (h : ∀ m, ¬Least m) :
    IsGreatest {a : ℝ | ∀ s : Finset Plane, a * terminalPrice s ≤ steiner dist s}
      ((7+Real.sqrt 2)/10) :=
  ⟨plane_of_no_least h,fun _ k => ratio_upper k⟩

end Oct.Motion.PlaneLift
