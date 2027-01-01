import OctLocalTurn
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

open Sector
variable {s t' : Finset Plane} {P Q : List Block}
  {a b c d a' b' : Block} {A B : Assembly.Matrix} {i j z : Plane}

theorem step_lt {v w : V} {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (nv : N v = 1) (gap : N (v-w) = 1) (half : N (v-(1/2:ℝ) • w) < 1) :
    N (b • v-a • w) < b := by
  rcases le_total (2*a) b with h|h
  · have eq : b • v-a • w = (b-2*a) • v+(2*a) • (v-(1/2:ℝ) • w) := by
      simp only [smul_sub,sub_smul,smul_smul,show (2*a)*(1/2)=a by ring]; abel
    rw [eq]
    apply lt_of_le_of_lt (N_add_le _ _)
    rw [N_smul,N_smul,nv,abs_of_nonneg (sub_nonneg.mpr h),abs_of_pos (by linarith : 0<2*a)]
    linarith only [mul_lt_mul_of_pos_left half ha]
  have eq : b • v-a • w = (2*a-b) • (v-w)+(2*(b-a)) • (v-(1/2:ℝ) • w) := by
    ext <;> simp <;> ring
  rw [eq]
  apply lt_of_le_of_lt (N_add_le _ _)
  rw [N_smul,N_smul,gap,abs_of_nonneg (sub_nonneg.mpr h),abs_of_pos (by linarith : 0<2*(b-a))]
  linarith only [mul_lt_mul_of_pos_left half (sub_pos.mpr hb)]

theorem turn_b : turn Model.b = -Model.b := by
  ext <;> simp [turn,Model.b,u] <;> linarith only [r_sq]

theorem only_price {a b : ℝ} (pa : 0<a) (pb : 0<b)
    (hi : max a b ≤ N (a • (-Model.c)-b • (turn Model.b))) : a=b := by
  rw [turn_b] at hi
  have pair : N (-Model.c - -Model.b) = 1 := by
    rw [show -Model.c - -Model.b = Model.b-Model.c by abel]
    exact d12
  rcases lt_trichotomy a b with l|e|l
  · rw [N_sub_comm] at hi pair
    apply False.elim
    apply (step_lt pa l (by rw [N_neg];exact b_norm) pair _).not_ge ((le_max_right _ _).trans hi)
    apply lt_of_le_of_lt (b:=(15:ℝ)/16) _ (by norm_num)
    apply four.mpr
    constructor <;> simp [Model.b,Model.c,q,abs_le] <;> constructor <;>
      linarith only [rL,rH,r_sq]
  · exact e
  apply False.elim
  apply (step_lt pb l (by rw [N_neg];exact c_norm) pair _).not_ge ((le_max_left _ _).trans hi)
  apply lt_of_le_of_lt (b:=(15:ℝ)/16) _ (by norm_num)
  apply four.mpr
  constructor <;> simp [Model.b,Model.c,q,abs_le] <;> constructor <;>
    linarith only [rL,rH,r_sq]

theorem contact_of_tip (same : a.sites = b.sites) (h : j ∈ Model.six) (d : dist i j = 1) :
    b.Contact (a.place i) (a.orient (j.pt-i.pt)) := by
  refine ⟨?_,a.place j,by rw [← same];exact Recover.site _ h,?_⟩
  · rw [a.symmetry.norm,← Plane.dist_def,dist_comm,d]
  rw [← Block.same_scale same]
  simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,a.symmetry.sub]

theorem mark_of_tip (same : a.sites = b.sites) (h : i ∈ Model.six) :
    a.place i ∈ b.sites := by rw [← same];exact Recover.site _ h

end Oct.LocalBound
