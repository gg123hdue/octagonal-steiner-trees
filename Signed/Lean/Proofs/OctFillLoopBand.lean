import OctFillLoopTree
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
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

/-- The open chain has eight internal joints. Its head and tail are
separate marked points exactly one unit apart. -/
def band : List Tile :=
  [⟨((0,0),(0,0)),0,false⟩,
   ⟨((-8,-4),(32,4)),0,false⟩,
   ⟨((-16,-8),(64,8)),1,false⟩,
   ⟨((-16,4),(72,28)),3,true⟩,
   ⟨((-8,24),(72,40)),4,true⟩,
   ⟨((24,28),(64,36)),5,true⟩,
   ⟨((24,40),(56,16)),6,true⟩,
   ⟨((16,36),(24,12)),5,false⟩,
   ⟨((16,24),(16,-8)),6,false⟩]

theorem accepted : check band = true := by decide +kernel
theorem drawing : Draw band := sound accepted

end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.drawing
