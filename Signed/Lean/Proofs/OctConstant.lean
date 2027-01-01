import OctReduction
import BridgeRegular
import MotionSharp

/-! The marked-disk inequality and the sharp constant for finite
octagonal plane networks. No regularity, positioning, combinatorial,
cardinality or finite-verification hypothesis is required. -/
set_option autoImplicit false
noncomputable section
namespace Oct
open Oct.Marked Oct.Motion Oct.Extremal Oct.MST
open scoped Classical

theorem arms : Arbor.Survive := by
  intro M J V _ _ _ _ _ _ T q R s l p home h many budget
  exact h.regular many budget

theorem no_obstruction : ∀ m, ¬ Least m := Reduction.no_least arms

/-- The abstract geometry uses all labels, marked or not, when computing
the bottleneck metric. It allows weak developments. -/
theorem marked_disk {V : Type} [DecidableEq V] {D : Complex V}
    (poly : Polygon D) {p : V → Plane} (valid : Valid D p) (s : Finset (Label D)) :
    ((7+Real.sqrt 2)/10) * price (labelDist D p) s ≤ markedS D p s :=
  Reduction.disk arms poly valid s

theorem network {s : Finset Plane} {K : List (Plane × Plane)} (net : Network s K) :
    ((7+Real.sqrt 2)/10) * PlaneLift.terminalPrice s ≤ weight dist K :=
  PlaneLift.network_of_no_least no_obstruction net

theorem plane (s : Finset Plane) :
    ∃ w : ℝ, IsLeast {z | TreeCost dist s z} w ∧
      ((7+Real.sqrt 2)/10)*w ≤ steiner dist s :=
  Reduction.plane arms s

theorem six :
    PlaneLift.Six.terminals.card = 6 ∧
    PlaneLift.terminalPrice PlaneLift.Six.terminals = 5 ∧
    steiner dist PlaneLift.Six.terminals = (7+Real.sqrt 2)/2 :=
  ⟨PlaneLift.witness.1,PlaneLift.witness.2.1,PlaneLift.exact_six no_obstruction⟩

theorem sharp :
    IsLeast {z : ℝ | ∃ s : Finset Plane, 2 ≤ s.card ∧
      steiner dist s / PlaneLift.terminalPrice s = z} ((7+Real.sqrt 2)/10) :=
  PlaneLift.sharp no_obstruction

theorem greatest :
    IsGreatest {a : ℝ | ∀ s : Finset Plane, a * PlaneLift.terminalPrice s ≤ steiner dist s}
      ((7+Real.sqrt 2)/10) :=
  PlaneLift.best_constant no_obstruction

theorem max_saving :
    IsGreatest {z : ℝ | ∃ s : Finset Plane, 2 ≤ s.card ∧
      1 - steiner dist s / PlaneLift.terminalPrice s = z} ((3-Real.sqrt 2)/10) := by
  obtain ⟨⟨A,hA,e⟩,b⟩ := sharp
  constructor
  · exact ⟨A,hA,by rw [e];ring⟩
  · rintro _ ⟨s,hs,rfl⟩
    have c := b (show steiner dist s / PlaneLift.terminalPrice s ∈ PlaneLift.ratios from
      ⟨s,hs,rfl⟩)
    linarith

end Oct
