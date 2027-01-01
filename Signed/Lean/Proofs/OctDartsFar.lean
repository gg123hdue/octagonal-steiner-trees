import OctDartsPrice

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop Metric

variable {w : Pose2} {g i j : ℕ} {D B : ℝ} {x z : Plane}

theorem radius4 (j : ℕ) (h : j<10) : N (fid j).pt ≤ 4 := by
  have u : below (raw j) (sint 32) := by interval_cases j <;> decide +kernel
  have k := below_sound u
  rw [raw_eq,N_smul,abs_of_pos (by norm_num),val_int] at k
  norm_num at k
  linarith

theorem trace_bound {a : Block}
    (p : ∀ j < 10, dist (a.place (fid j)) z ≤ B) (h : x ∈ part a) : dist x z ≤ B := by
  obtain ⟨i,j,ij,t,⟨l,r⟩,rfl⟩ := from_rod false h
  obtain ⟨hi,hj,_⟩ := in_rods false _ ij
  have d := convex_pair _ z _ z (p i hi) (p j hj) l r
  rw [show Plane.segmentMap z z t = z by simp [Plane.segmentMap]] at d
  exact d

def origin : Plane := ⟨0⟩
def farShift (x : V) : Pose2 := ⟨1,1,x,zero_lt_one,zero_lt_one⟩

theorem base_tip (g i : ℕ) (x : V) : (build2 (farShift x) g i true).place (fid 0) = ⟨x⟩ := by
  apply Plane.ext
  have z : (fid 0).pt = 0 := rfl
  simp only [build2,Block.place,ite_true,farShift,z,(act_move g).zero_eq,smul_zero,add_zero]

theorem origin_tip (g i : ℕ) (w : Pose2) :
    (build2 w g i false).place (fid i) = origin := Plane.ext (start_at w g i)

theorem len_a (g : ℕ) (hi : i<3) (v : V) (j : ℕ) (hj : j<10) :
    dist ((build2 (farShift v) g i false).place (fid j)) origin ≤ 8 := by
  rw [Plane.dist_def]
  change N (-((1:ℝ) • (fid i).pt) + (1:ℝ) • (fid j).pt - 0) ≤ 8
  rw [sub_zero,one_smul,one_smul]
  have n : N (-(fid i).pt) = N (fid i).pt := by simp
  exact (N_add_le _ _).trans (by rw [n];linarith [radius4 i (by omega),radius4 j hj])

theorem len_b (g i : ℕ) (v : V) (j : ℕ) (hj : j<10) :
    dist ((build2 (farShift v) g i true).place (fid j)) (⟨v⟩ : Plane) ≤ 4 := by
  rw [Plane.dist_def]
  change N (v + (1:ℝ) • act g (fid j).pt-v) ≤ 4
  rw [one_smul,add_sub_cancel_left,(act_move g).norm]
  exact radius4 j hj

theorem len_origin (v : V) : dist (⟨v⟩ : Plane) origin = N v := by
  rw [Plane.dist_def]
  simp [origin]

theorem shift_cost (g : ℕ) (hi : i<3) (v : V) :
    extent (farShift v) g i ≤ N v + 8 ∧
    ∀ j ∈ tips, N v - 4 ≤ separationAt (farShift v) g i j := by
  have a : origin ∈ part (build2 (farShift v) g i false) := by
    rw [← origin_tip g i (farShift v)]
    exact on_trace _ (by simp [allVertices];omega)
  have b : (⟨v⟩ : Plane) ∈ part (build2 (farShift v) g i true) := by
    rw [← base_tip g i v]
    exact on_trace _ (by decide)
  constructor
  · apply hausdorffDist_le_of_mem_dist (by linarith [N_nonneg v])
    · intro y hy
      have u := trace_bound (len_a g hi v) hy
      exact ⟨_,b,by linarith only [u,dist_triangle y origin (⟨v⟩ : Plane),len_origin v,dist_comm origin (⟨v⟩ : Plane)]⟩
    intro y hy
    have u := trace_bound (len_b g i v) hy
    exact ⟨_,a,by linarith only [u,dist_triangle y (⟨v⟩ : Plane) origin,len_origin v]⟩
  intro j hj
  have u := len_b g i v j (by simp [tips] at hj;omega)
  rw [separationAt,origin_tip]
  have u' := dist_triangle origin ((build2 (farShift v) g i true).place (fid j)) (⟨v⟩ : Plane)
  rw [dist_comm origin (⟨v⟩ : Plane),len_origin] at u'
  linarith only [u,u']

end Oct.One.Darts
#print axioms Oct.One.Darts.shift_cost
