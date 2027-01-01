import OctAlignedBottom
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

open Oct.Proximity

theorem arm_ends (e : Aligned a b M) (edge : (i,j) ∈ Model.arms) :
    dist (a.place i) (b.place i) ≤ M ∧ dist (a.place j) (b.place j) ≤ M := by
  obtain ⟨h0,h1⟩ := e.bottom
  obtain ⟨h3,h2⟩ := (align_swap e).bottom
  rw [a.opp_J0,b.opp_J0] at h3
  rw [a.opp_J1,b.opp_J1] at h2
  simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨e p₀ (by simp [Model.six]),h0⟩
  · exact ⟨e p₁ (by simp [Model.six]),h0⟩
  · exact ⟨e p₂ (by simp [Model.six]),h1⟩
  · exact ⟨e p₃ (by simp [Model.six]),h2⟩
  · exact ⟨e p₄ (by simp [Model.six]),h3⟩
  · exact ⟨e p₅ (by simp [Model.six]),h3⟩
  · exact ⟨h0,h1⟩
  · exact ⟨h1,h2⟩
  exact ⟨h2,h3⟩

theorem Aligned.cover (e : Aligned a b M) (m : z ∈ part a) :
    ∃ y ∈ part b, dist z y ≤ M := by
  obtain ⟨l,h,j⟩ := m
  rw [Block.rods,← check_arms] at h
  obtain ⟨⟨i,w⟩,fo,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,⟨u0,u1⟩,rfl⟩ := j
  obtain ⟨hi,hw⟩ := arm_ends e fo
  refine ⟨_,⟨(b.place i,b.place w),?_,u,⟨u0,u1⟩,rfl⟩,Example.convex_pair _ _ _ _ hi hw u0 u1⟩
  rw [Block.rods,← check_arms]
  exact List.mem_map.mpr ⟨(i,w),fo,rfl⟩

end Oct.LocalBound
