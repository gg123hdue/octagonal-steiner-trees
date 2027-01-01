import OctFineModelGap
import OctFineModelPad

/-! Geometric inputs for the shifted-grid lower example. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch

@[simp] theorem fine_scale {L : ℝ} (hl : 0<L) (v : V) : (fineBlock L hl v).scale=L := rfl

end Oct.GridProof
#print axioms Oct.GridProof.fine_shift
#print axioms Oct.GridProof.fine_pick
#print axioms Oct.GridProof.fine_cost
#print axioms Oct.GridProof.fine_gap
#print axioms Oct.GridProof.pad_one
