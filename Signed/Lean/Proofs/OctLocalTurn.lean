import OctFirm
import OctLocalCap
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

/-- Relative model frame at a shared short arm. -/
def turn (v : V) : V := (u*(v.1-v.2),-u*(v.1+v.2))

def Test (i : Plane) (k : ℕ) (e : Bool) :=
  ∃ a ∈ Model.six, ∃ b ∈ Model.six,
    dist p₂ a = 1 ∧ dist i b = 1 ∧
    N ((a.pt-p₂.pt) - spin k (reflect e (b.pt-i.pt))) ≤ 15/16

theorem box (v : V) (i : |v.1| ≤ 1/2) (j : |v.2| ≤ 1/2) :
    N v ≤ 15/16 := by
  rw [N_as_max,max_le_iff]
  have h : q ≤ 1/2 := by unfold q;linarith only [r_hi]
  constructor <;> linarith only [i,j,h,
    mul_le_mul_of_nonneg_left i q_nn,mul_le_mul_of_nonneg_left j q_nn]

theorem wide_box (v : V) (i : |v.1| ≤ 3/4) (j : |v.2| ≤ 1/4) :
    N v ≤ 15/16 := by
  rw [N_as_max,max_le_iff]
  have h : q ≤ 1/2 := by unfold q;linarith only [r_hi]
  constructor <;> linarith only [i,j,h,
    mul_le_mul_of_nonneg_left i q_nn,mul_le_mul_of_nonneg_left j q_nn]

theorem rot3 (v : V) : spin 3 v = cw (v.2,-v.1) := by
  rw [show 3=1+2 by rfl,spin_sum,spin_two];rfl

theorem rot5 (v : V) : spin 5 v = -cw v := by
  rw [show 5=4+1 by rfl,spin_sum,spin_four];rfl

theorem rot6 (v : V) : spin 6 v = -(v.2,-v.1) := by
  rw [show 6=4+2 by rfl,spin_sum,spin_four,spin_two]

theorem rot7 (v : V) : spin 7 v = -cw (v.2,-v.1) := by
  rw [show 7=4+3 by rfl,spin_sum,spin_four,rot3]

theorem special (v : V) : spin 7 (reflect true v) = turn v := by
  rw [rot7]
  ext <;> simp [reflect,mirror,cw,turn] <;> ring


local macro "dircalc" : tactic => `(tactic|
  (simp [p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,abs_le,reflect,mirror,spin,cw,u] <;>
    (repeat' apply And.intro) <;> linarith only [r_hi,r_lo,r_sq]))

theorem class0 (k : ℕ) (e : Bool) (lt : k < 8) :
    (∀ v, spin k (reflect e v) = turn v) ∨ Test p₀ k e := by
  cases e <;> interval_cases k
  · right
    refine ⟨p₃,by simp [Model.six],p₁,by simp [Model.six],d23,d01,?_⟩
    apply box <;> dircalc
  · right
    refine ⟨p₁,by simp [Model.six],p₁,by simp [Model.six],((dist_comm p₂ p₁).trans d12),d01,?_⟩
    apply box <;> dircalc
  · right
    refine ⟨p₀,by simp [Model.six],p₁,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d01,?_⟩
    rw [spin_two]
    apply box <;> dircalc
  · right
    refine ⟨p₁,by simp [Model.six],p₂,by simp [Model.six],((dist_comm p₂ p₁).trans d12),d02,?_⟩
    rw [rot3]
    apply box <;> dircalc
  · right
    refine ⟨p₀,by simp [Model.six],p₂,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d02,?_⟩
    rw [spin_four]
    apply box <;> dircalc
  · right
    refine ⟨p₀,by simp [Model.six],p₂,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d02,?_⟩
    rw [rot5]
    apply wide_box <;> dircalc
  · right
    refine ⟨p₄,by simp [Model.six],p₁,by simp [Model.six],d24,d01,?_⟩
    rw [rot6]
    apply box <;> dircalc
  · right
    refine ⟨p₄,by simp [Model.six],p₁,by simp [Model.six],d24,d01,?_⟩
    rw [rot7]
    apply box <;> dircalc
  · right
    refine ⟨p₄,by simp [Model.six],p₂,by simp [Model.six],d24,d02,?_⟩
    apply box <;> dircalc
  · right
    refine ⟨p₃,by simp [Model.six],p₂,by simp [Model.six],d23,d02,?_⟩
    apply box <;> dircalc
  · right
    refine ⟨p₃,by simp [Model.six],p₂,by simp [Model.six],d23,d02,?_⟩
    rw [spin_two]
    apply box <;> dircalc
  · right
    refine ⟨p₁,by simp [Model.six],p₂,by simp [Model.six],((dist_comm p₂ p₁).trans d12),d02,?_⟩
    rw [rot3]
    apply box <;> dircalc
  · right
    refine ⟨p₀,by simp [Model.six],p₂,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d02,?_⟩
    rw [spin_four]
    apply box <;> dircalc
  · right
    refine ⟨p₀,by simp [Model.six],p₁,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d01,?_⟩
    rw [rot5]
    apply box <;> dircalc
  · right
    refine ⟨p₀,by simp [Model.six],p₁,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d01,?_⟩
    rw [rot6]
    apply box <;> dircalc
  · exact .inl special

end Oct.LocalBound
