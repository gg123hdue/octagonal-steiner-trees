import OctSoloValue
import OctSoloVerify
import OctSoloC00
import OctSoloC01
import OctSoloC02
import OctSoloC10
import OctSoloC11
import OctSoloC12
import OctSoloC20
import OctSoloC21
import OctSoloC22
import OctSoloC30
import OctSoloC31
import OctSoloC32
import OctSoloC40
import OctSoloC41
import OctSoloC42
import OctSoloC50
import OctSoloC51
import OctSoloC52
import OctSoloC60
import OctSoloC61
import OctSoloC62
import OctSoloC70
import OctSoloC71
import OctSoloC72

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

variable {g i : ℕ} {p : Config}

/-- The finite projection problem has one exceptional direction and one ray. -/
theorem equality_parameters (hg : g<8) (hi : i<3) (pos : p.pos)
    (visible : Visible g i p) (distant : Distant g i p) : shape g i p := by
  have op := start visible distant
  interval_cases g <;> interval_cases i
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

theorem finite_bound (hg : g<8) (hi : i<3) (pos : p.pos)
    (visible : Visible g i p) : ∃ j ∈ tips, N (atPt g i p true j) ≤ rho * (5*p.d) := by
  by_cases h : Distant g i p
  · exact ⟨3,by decide,rigid_term pos (equality_parameters hg hi pos visible h)⟩
  unfold Distant at h
  push Not at h
  obtain ⟨j,m,w⟩ := h
  exact ⟨j,m,w.le⟩

end Oct.One
#print axioms Oct.One.equality_parameters
#print axioms Oct.One.finite_bound
