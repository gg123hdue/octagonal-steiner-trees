import OctForces
import Mathlib.Data.Fintype.Pi

/-! The one-sided maximum over all choices of supporting octagon
facets, including every junction velocity as a free coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Pressure
open Finset Oct.Lattice
variable {X H : Type*} [Fintype H] [DecidableEq X]

structure Arms (X H : Type*) where
  src : H → X
  dst : H → X

namespace Arms

def diff (A : Arms X H) (p : X → Vec) (i : H) := p (A.dst i) - p (A.src i)
def cost (A : Arms X H) (p : X → Vec) := ∑ i, N (A.diff p i)
def loads (A : Arms X H) (f : H → Vec) : X → Vec :=
  ∑ i, flow (A.src i) (A.dst i) (f i)
def choice (A : Arms X H) (a : H → Face) : X → Vec :=
  A.loads (fun i => cov (a i))

variable [Fintype X]
theorem pair_eq (A : Arms X H) (f : H → Vec) (p : X → Vec) :
    pair (A.loads f) p = ∑ i, dot (f i) (A.diff p i) := by
  rw [loads,pair_sum]
  simp only [pair_flow,diff]

theorem choice_le (A : Arms X H) (p : X → Vec) (a : H → Face) :
    pair (A.choice a) p ≤ A.cost p := by
  rw [choice, pair_eq]
  exact sum_le_sum fun i _ => cov_le _ _

theorem attain (A : Arms X H) (p : X → Vec) :
    ∃ a : H → Face, pair (A.choice a) p = A.cost p := by
  choose a ha using fun i => cov_attain (A.diff p i)
  refine ⟨a,?_⟩
  rw [choice,pair_eq,cost]
  simp_rw [ha]

theorem active (A : Arms X H) (p : X → Vec) (a : H → Face)
    (h : pair (A.choice a) p = A.cost p) (i : H) :
    Supports (A.diff p i) (cov (a i)) := by
  refine ⟨le_antisymm (cov_le _ _) ?_,cov_le _⟩
  rw [choice, pair_eq,cost] at h
  by_contra! hq
  exact h.not_lt (sum_lt_sum (fun j _ => cov_le (a j) (A.diff p j)) ⟨i,mem_univ _,hq⟩)

theorem average (A : Arms X H) (p : X → Vec) {K : Type*} [Fintype K]
    (a : K → H → Face) (ha : ∀ j, pair (A.choice (a j)) p = A.cost p)
    {w : K → ℝ} (hw : Mixture w) :
    ∃ f : H → Vec, (∀ i, Supports (A.diff p i) (f i)) ∧
      A.loads f = ∑ j, w j • A.choice (a j) := by
  let f (i : H) := ∑ j, w j • cov (a j i)
  refine ⟨f, fun i => supports_convex _ hw (fun j => A.active p (a j) (ha j) i), ?_⟩
  simp only [f,choice,loads,flow_sum,flow_smul,Finset.smul_sum]
  exact sum_comm

end Arms
end Oct.Pressure
