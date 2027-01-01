import OctDartsStart
import OctDartsC00
import OctDartsC01
import OctDartsC02
import OctDartsC10
import OctDartsC11
import OctDartsC12
import OctDartsC20
import OctDartsC21
import OctDartsC22
import OctDartsC30
import OctDartsC31
import OctDartsC32
import OctDartsC40
import OctDartsC41
import OctDartsC42
import OctDartsC50
import OctDartsC51
import OctDartsC52
import OctDartsC60
import OctDartsC61
import OctDartsC62
import OctDartsC70
import OctDartsC71
import OctDartsC72
import OctDartsC102

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

variable {g i : ℕ} {p : Config}

/-- The second regime at 6,2 is formalized by the identical reflection 10. -/
def rangeOK (g i : ℕ) := (g<8 ∧ i<3) ∨ (g=10 ∧ i=2)

theorem solve (range : rangeOK g i) (pos : p.pos)
    (visible : meets g i p) (distant : large g i p) : outcome g i p := by
  have op := prepare visible distant
  rcases range with ⟨hg,hi⟩|⟨rfl,rfl⟩
  · interval_cases g <;> interval_cases i
    · exact checked pos op ok00
    · exact checked pos op ok01
    · exact checked pos op ok02
    · exact checked pos op ok10
    · exact checked pos op ok11
    · exact checked pos op ok12
    · exact checked pos op ok20
    · exact checked pos op ok21
    · exact checked pos op ok22
    · exact checked pos op ok30
    · exact checked pos op ok31
    · exact checked pos op ok32
    · exact checked pos op ok40
    · exact checked pos op ok41
    · exact checked pos op ok42
    · exact checked pos op ok50
    · exact checked pos op ok51
    · exact checked pos op ok52
    · exact checked pos op ok60
    · exact checked pos op ok61
    · exact checked pos op ok62
    · exact checked pos op ok70
    · exact checked pos op ok71
    · exact checked pos op ok72
  exact checked pos op ok102

theorem finite_table (range : rangeOK g i) (pos : p.pos) (visible : meets g i p) :
    (∃ j ∈ tips, N (atPt g i p true j) ≤ rate g i * (5*p.d)) ∧
    (large g i p → specialCell g i → fixedShape (value g i) p) := by
  by_cases h : large g i p
  · have s := solve range pos visible h
    exact ⟨s.1,fun _ => s.2⟩
  refine ⟨?_,fun k => (h k).elim⟩
  unfold large at h
  push Not at h
  obtain ⟨j,hj,lt⟩ := h
  exact ⟨j,hj,lt.le⟩

end Oct.One.Darts
#print axioms Oct.One.Darts.finite_table
