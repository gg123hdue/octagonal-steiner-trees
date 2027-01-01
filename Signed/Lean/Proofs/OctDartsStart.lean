import OctDartsVerify

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

variable {g i : ℕ} {p : Config}

def meets (g i : ℕ) (p : Config) :=
  ∀ b, ∀ j ∈ required g i b, ∃ k ∈ init (.hit b j), ∀ n, n<16 →
    ∃ u ∈ ends k, see n (atPt g i p b j - atPt g i p (!b) u) ≤ 10*p.d

def large (g i : ℕ) (p : Config) :=
  ∀ j ∈ tips, rate g i * (5*p.d) ≤ N (atPt g i p true j)

theorem prepare (v : meets g i p) (bad : large g i p) : available g i p init := by
  intro z
  cases z with
  | far j =>
    obtain ⟨n,hn,reach⟩ := maximal (atPt g i p true j) j
    refine ⟨n,hn,?_⟩
    intro hj
    refine ⟨?_,reach⟩
    rw [far_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (positive _ _).le (by linarith only [reach,bad j hj])
  | hit b j =>
    by_cases hj : j ∈ required g i b
    · obtain ⟨k,hk,z⟩ := v b j hj
      refine ⟨k,hk,?_⟩
      intro _ n hn
      obtain ⟨u,hu,x⟩ := z n hn
      exact ⟨u,hu,by rw [diagram_eq];exact sub_nonpos.mpr x⟩
    refine ⟨0,by simp [init],?_⟩
    exact fun h => (hj h).elim

end Oct.One.Darts
#print axioms Oct.One.Darts.prepare
