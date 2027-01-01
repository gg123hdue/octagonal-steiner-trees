import OctWidthOrdinary
import OctExampleCross
import OctWidthCount
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section
namespace Oct.Recover.Precise.Example3
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric


open Oct.Example
def initial : Pose := ⟨((0,0),(0,0)), (10000*mag,0), .axis,false⟩
def middle : Pose := ⟨((0,0),(0,0)), (5000*mag,-2500*mag), .axis,true⟩
def finalB : Pose := armPose middle 4 (10000*mag,0) .minusExchange
def loop : Side := (Side.seed middle).attach 4 (10000*mag,0) .minusExchange

theorem pass : loop.audit := by decide +kernel
theorem overlap : crosses middle.anchor loop.rows (records initial initial.radius) := by decide +kernel

theorem initial_good : initial.safe := by decide +kernel
theorem final_good : finalB.safe := by decide +kernel

theorem build : ∃ s A, Layout s A [middle.realize,finalB.realize,initial.realize] := by
  obtain ⟨s,A,h,_,_⟩ := (loop.correct pass).meet (body_single initial initial_good) rfl overlap
  exact ⟨s,A,h⟩

theorem heights : initial.realize.scale=1 ∧ finalB.realize.scale=1 := by
  rw [initial.size initial_good,finalB.size final_good]
  norm_num [amount,initial,finalB,armPose,Pose.radius,prod,sint,unit,Example.val,mag,err]

theorem delta :
    (finalB.realize.place p₀).pt - (initial.realize.place p₀).pt = (r/8, -3*(2-r)/8) := by
  change (finalB.realize.place (fid 0)).pt - (initial.realize.place (fid 0)).pt = _
  rw [finalB.place final_good,initial.place initial_good,zero_key,zero_key]
  ext <;> norm_num [decode,coord,readV,Example.val,initial,finalB,armPose,middle,Pose.atN,Face.send,raw,
    timesV,prod,unit,mag,err] <;> ring

theorem price : dist (finalB.realize.place p₀) (initial.realize.place p₀) = 1-u := by
  rw [Plane.dist_def,delta,N_as_max]
  simp only [abs_of_pos (show 0 < r/8 by linarith [r_lo]),abs_of_neg (show -3*(2-r)/8 < 0 by linarith [r_hi])]
  unfold q u
  apply le_antisymm
  · rw [max_le_iff];constructor <;> linarith [r_sq,r_lo,r_hi]
  exact le_max_of_le_right (by linarith [r_sq])

end Oct.Recover.Precise.Example3
#print axioms Oct.Recover.Precise.Example3.price
#print axioms Oct.Recover.Precise.Example3.build
