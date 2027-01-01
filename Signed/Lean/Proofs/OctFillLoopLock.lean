import OctFillLoopBand
import OctFillLoopFaces
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}

namespace Loop
open Oct.Example
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

/-- Contact witnesses for each of the six sites of each tile, in order. -/
def pairs : List (ℕ × ℕ) :=
  [(2,53),(0,3),(0,3),(1,5),(2,5),(3,7),(3,7),(5,9),(5,9),(7,11),(8,11),(9,14),(9,14),(11,15),(11,15),(13,17),(14,17),(15,19),(15,19),(17,21),(17,21),(19,23),(20,23),(21,25),(21,25),(23,27),(23,27),(25,29),(26,29),(27,31),(27,31),(29,33),(29,33),(31,35),(32,35),(33,37),(33,37),(35,39),(35,39),(37,41),(38,41),(39,43),(39,43),(41,45),(41,45),(43,47),(44,47),(45,50),(45,50),(47,51),(47,51),(49,53),(50,53),(0,51)]

theorem sealed : fence (pts band) (pts band) pairs = true := by decide +kernel


end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.sealed
