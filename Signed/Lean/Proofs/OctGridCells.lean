import OctGridTree

/-! Open cells for the square-grid indices before subdivision. -/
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
variable {i j v w : Grid} {C U : Finset Grid}


def axis (x : Plane) : ℝ := (q*x.pt.1+x.pt.2)/4
def skew (x : Plane) : ℝ := (-x.pt.1+q*x.pt.2)/(4*(r-1/2))
def other (x : Plane) : ℝ := axis x-skew x

def centre (i : Grid) := Switch.pt (start (twice i))
def cell (i : Grid) : Set Plane :=
  {x | |axis x-i.1| < 1 ∧ |other x-i.2| < 1}

theorem centres (i : Grid) : axis (centre i)=i.1 ∧ other (centre i)=i.2 := by
  have direct := form_b (start (twice i))
  have gap := form_c (start (twice i))
  unfold other axis skew centre Switch.pt
  rw [direct,gap]
  simp only [start,twice,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  have nr : r-1/2 ≠ 0 := by linarith [r_lo]
  constructor
  · ring
  rw [show (r-1/2)*(2*(2*(i.1:ℝ)-2*i.2))/(4*(r-1/2))=((i.1:ℝ)-i.2) by
    apply (div_eq_iff (mul_ne_zero (by norm_num) nr)).mpr;ring]
  ring

theorem axis_close (x y : Plane) : |axis x-axis y| ≤ dist x y / 4 := by
  have upper := N_major_y (x.pt-y.pt)
  rw [Plane.dist_def,axis,axis,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [show q*x.pt.1+x.pt.2-(q*y.pt.1+y.pt.2)=q*(x.pt.1-y.pt.1)+(x.pt.2-y.pt.2) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg q_nn];exact upper

theorem skew_close (x y : Plane) : |skew x-skew y| ≤ dist x y/3 := by
  have upper := N_major_x (x.pt-y.pt)
  have pos : 3 ≤ 4*(r-1/2) := by linarith [r_lo]
  rw [skew,skew,← sub_div,abs_div,abs_of_pos (by linarith : 0<4*(r-1/2))]
  apply div_le_div₀ dist_nonneg _ (by norm_num) pos
  rw [show -x.pt.1+q*x.pt.2-(-y.pt.1+q*y.pt.2)= -(x.pt.1-y.pt.1)+q*(x.pt.2-y.pt.2) by ring]
  apply (abs_add_le ..).trans
  rw [abs_neg,abs_mul,abs_of_nonneg q_nn];exact upper

theorem axis_lip (x y : Plane) : |axis x-axis y| ≤ dist x y := by
  linarith [axis_close x y,show 0 ≤ dist x y from dist_nonneg]

theorem other_lip (x y : Plane) : |other x-other y| ≤ dist x y := by
  unfold other;rw [sub_sub_sub_comm]
  linarith [axis_close x y,skew_close x y,abs_sub (axis x-axis y) (skew x-skew y),
    show 0 ≤ dist x y from dist_nonneg]

theorem cell_open (i : Grid) : IsOpen (cell i) := by
  have a : Continuous axis := (show LipschitzWith 1 axis from LipschitzWith.of_dist_le_mul (fun x y =>
    by simpa [Real.dist_eq] using axis_lip x y)).continuous
  have b : Continuous other := (show LipschitzWith 1 other from LipschitzWith.of_dist_le_mul (fun x y =>
    by simpa [Real.dist_eq] using other_lip x y)).continuous
  exact (isOpen_lt (a.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (b.sub continuous_const).abs continuous_const)

theorem cell_exists (x : Plane) : ∃ i, x ∈ cell i := by
  exact ⟨(⌊axis x⌋,⌊other x⌋),by
    simp only [cell,Set.mem_ofPred_eq,abs_lt]
    exact ⟨⟨by linarith [Int.floor_le (axis x)],by linarith [Int.lt_floor_add_one (axis x)]⟩,
      ⟨by linarith [Int.floor_le (other x)],by linarith [Int.lt_floor_add_one (other x)]⟩⟩⟩

theorem linear_bound (x y : Plane) (ha : |axis x-axis y| ≤ 1)
    (hb : |other x-other y| ≤ 1) : dist x y ≤ 22 := by
  let v := x.pt-y.pt
  have horiz : |q*v.1+v.2| ≤ 4 := by
    change |q*(x.pt.1-y.pt.1)+(x.pt.2-y.pt.2)| ≤ 4
    rw [show q*(x.pt.1-y.pt.1)+(x.pt.2-y.pt.2)=4*(axis x-axis y) by unfold axis;ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  have skewL : |skew x-skew y| ≤ 2 := by
    unfold other at hb
    rw [abs_le] at ha hb ⊢;constructor <;> linarith
  have vert : |-v.1+q*v.2| ≤ 8 := by
    change |-(x.pt.1-y.pt.1)+q*(x.pt.2-y.pt.2)| ≤ 8
    rw [show -(x.pt.1-y.pt.1)+q*(x.pt.2-y.pt.2)=4*(r-1/2)*(skew x-skew y) by
      unfold skew;have h : r-1/2 ≠ 0 := by linarith [r_lo]
      rw [← sub_div,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h)];ring,abs_mul,abs_of_pos (by linarith [r_lo] : 0<4*(r-1/2))]
    nlinarith [mul_le_mul_of_nonneg_left skewL (show 0≤4*(r-1/2) by linarith [r_lo]),r_hi]
  have q0 : q ≤ 1/2 := by unfold q;linarith [r_hi]
  have a1 : |v.1| ≤ 8+1/2*|v.2| := by
    have hi := abs_sub (-v.1+q*v.2) (q*v.2)
    rw [add_sub_cancel_right,abs_neg,abs_mul,abs_of_nonneg q_nn] at hi
    linarith [mul_le_mul_of_nonneg_right q0 (abs_nonneg v.2)]
  have a2 : |v.2| ≤ 4+1/2*|v.1| := by
    have hi := abs_sub (q*v.1+v.2) (q*v.1)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg q_nn] at hi
    linarith [mul_le_mul_of_nonneg_right q0 (abs_nonneg v.1)]
  change N v ≤ _
  rw [N_as_max,max_le_iff]
  constructor <;> linarith [mul_le_mul_of_nonneg_right q0 (abs_nonneg v.1),
    mul_le_mul_of_nonneg_right q0 (abs_nonneg v.2)]

theorem in_range (m : x ∈ cell i) : dist x (centre i) ≤ 22 := by
  apply linear_bound
  · rw [(centres i).1];exact m.1.le
  rw [(centres i).2];exact m.2.le

end Oct.GridProof
#print axioms Oct.GridProof.in_range
