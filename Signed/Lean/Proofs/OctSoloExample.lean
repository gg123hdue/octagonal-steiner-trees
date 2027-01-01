import OctSoloValue
import OctSoloOrient
import OctFillLoopCode

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop

def leftSize : ℝ := val (22,6)
def rightSize : ℝ := val (12,16)
def left : Block :=
  ⟨-(leftSize • (fid 1).pt),leftSize,by
    norm_num [leftSize,val]
    linarith [r_lo],id,.base⟩
def right : Block :=
  ⟨(-18-21*r,40+15*r),rightSize,by
    norm_num [rightSize,val]
    linarith [r_lo],act 5,by
      exact turn_move.comp flipY_move⟩

def model (s : Bool) : Block := if s then right else left
def sample (s : Bool) (j : ℕ) := if s then second j else first j

theorem left_eq (j : ℕ) : left.place (fid j) = point16 (first j) := by
  apply Plane.ext
  simp only [Block.place,left,leftSize,point16,first,cardPt,Bool.false_eq_true,ite_false,
    read_times,read_sub,read_add,raw_eq,id_eq]
  module

theorem right_eq (j : ℕ) : right.place (fid j) = point16 (second j) := by
  apply Plane.ext
  have exp : (-18-21*r,40+15*r) =
      (1/16:ℝ) • readV ((-288,-336),(640,240)) := by
    ext <;> norm_num [readV,val] <;> ring
  change (-18-21*r,40+15*r) + rightSize • act 5 (fid j).pt =
    (1/16:ℝ) • readV (second j)
  rw [exp,second,read_add,read_times,cardPt,ite_eq_left rfl,action,smul_add]
  unfold rightSize
  module

theorem model_eq (s : Bool) (j : ℕ) : (model s).place (fid j) = point16 (sample s j) := by
  cases s
  · exact left_eq j
  exact right_eq j

def special : Pair := ((0,-160),(0,-160))

theorem interior :
    point16 special ∈ Plane.chords.join (point16 (second 5)) (point16 (second 9)) := by
  have a : 0 < 8+3*r := by linarith [r_lo]
  refine ⟨(6-2*r)/(8+3*r),⟨div_nonneg (by linarith [r_hi]) a.le,
    (div_le_one a).mpr (by linarith [r_lo])⟩,?_⟩
  apply Plane.ext
  have u : second 5 = ((96,-192),(-96,-128)) := by decide +kernel
  have w : second 9 = ((-32,-240),(32,-80)) := by decide +kernel
  rw [u,w]
  ext <;> norm_num [Plane.segmentMap,point16,readV,special,val] <;>
    field_simp <;> linarith only [r_sq]

end Oct.One
#print axioms Oct.One.model_eq
#print axioms Oct.One.interior
