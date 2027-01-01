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


local macro "dircalc" : tactic => `(tactic|
  (simp [p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,abs_le,reflect,mirror,spin,cw,u] <;>
    (repeat' apply And.intro) <;> linarith only [r_hi,r_lo,r_sq]))

theorem class2 (k : ℕ) (e : Bool) (lt : k < 8) :
    Test p₂ k e := by
  cases e <;> interval_cases k
  · refine ⟨p₀,by simp [Model.six],p₀,by simp [Model.six],((dist_comm p₂ p₀).trans d02),((dist_comm p₂ p₀).trans d02),?_⟩
    apply box <;> dircalc
  · refine ⟨p₀,by simp [Model.six],p₁,by simp [Model.six],((dist_comm p₂ p₀).trans d02),((dist_comm p₂ p₁).trans d12),?_⟩
    apply box <;> dircalc
  · refine ⟨p₀,by simp [Model.six],p₃,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d23,?_⟩
    rw [spin_two]
    apply box <;> dircalc
  · refine ⟨p₁,by simp [Model.six],p₄,by simp [Model.six],((dist_comm p₂ p₁).trans d12),d24,?_⟩
    rw [rot3]
    apply box <;> dircalc
  · refine ⟨p₀,by simp [Model.six],p₄,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d24,?_⟩
    rw [spin_four]
    apply box <;> dircalc
  · refine ⟨p₄,by simp [Model.six],p₁,by simp [Model.six],d24,((dist_comm p₂ p₁).trans d12),?_⟩
    rw [rot5]
    apply box <;> dircalc
  · refine ⟨p₃,by simp [Model.six],p₀,by simp [Model.six],d23,((dist_comm p₂ p₀).trans d02),?_⟩
    rw [rot6]
    apply box <;> dircalc
  · refine ⟨p₁,by simp [Model.six],p₀,by simp [Model.six],((dist_comm p₂ p₁).trans d12),((dist_comm p₂ p₀).trans d02),?_⟩
    rw [rot7]
    apply box <;> dircalc
  · refine ⟨p₀,by simp [Model.six],p₀,by simp [Model.six],((dist_comm p₂ p₀).trans d02),((dist_comm p₂ p₀).trans d02),?_⟩
    apply box <;> dircalc
  · refine ⟨p₃,by simp [Model.six],p₄,by simp [Model.six],d23,d24,?_⟩
    apply box <;> dircalc
  · refine ⟨p₃,by simp [Model.six],p₄,by simp [Model.six],d23,d24,?_⟩
    rw [spin_two]
    apply box <;> dircalc
  · refine ⟨p₁,by simp [Model.six],p₄,by simp [Model.six],((dist_comm p₂ p₁).trans d12),d24,?_⟩
    rw [rot3]
    apply box <;> dircalc
  · refine ⟨p₀,by simp [Model.six],p₄,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d24,?_⟩
    rw [spin_four]
    apply box <;> dircalc
  · refine ⟨p₀,by simp [Model.six],p₃,by simp [Model.six],((dist_comm p₂ p₀).trans d02),d23,?_⟩
    rw [rot5]
    apply box <;> dircalc
  · refine ⟨p₁,by simp [Model.six],p₁,by simp [Model.six],((dist_comm p₂ p₁).trans d12),((dist_comm p₂ p₁).trans d12),?_⟩
    rw [rot6]
    apply box <;> dircalc
  · refine ⟨p₀,by simp [Model.six],p₁,by simp [Model.six],((dist_comm p₂ p₀).trans d02),((dist_comm p₂ p₁).trans d12),?_⟩
    rw [rot7]
    apply box <;> dircalc

end Oct.LocalBound
