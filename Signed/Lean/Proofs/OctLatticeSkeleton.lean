import OctLatticeSixSites
import BridgeNative

/-!
The labeled ten-vertex model. A topological formula recovers every edge length.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift

namespace Assembly

namespace Skeleton
open Model

abbrev Id := Fin 10
def site : Id → Plane
  | 0 => p₀
  | 1 => p₁
  | 2 => p₂
  | 3 => p₃
  | 4 => p₄
  | 5 => p₅
  | 6 => J₀
  | 7 => J₁
  | 8 => J₂
  | _ => J₃

def ends : List Id := [0,1,2,3,4,5]
def bars : List (Id × Id) :=
  [(0,6),(1,6),(2,7),(3,8),(4,9),(5,9),(6,7),(7,8),(8,9)]
abbrev Adj (i j : Id) := (i,j) ∈ bars ∨ (j,i) ∈ bars
abbrev Tip (i : Id) := i ∈ ends
abbrev Middle (i : Id) := i = 7 ∨ i = 8

theorem listed : Bridge.RealGeometry.six.marks = ends.map (fun i => (site i).pt) := rfl

theorem drawn : Bridge.RealGeometry.six.rods =
    bars.map (fun p => ((site p.1).pt,(site p.2).pt)) := rfl

local instance (i j : Id) : Decidable (Adj i j) := by unfold Adj; infer_instance
local instance (i : Id) : Decidable (Tip i) := by unfold Tip; infer_instance
local instance (i : Id) : Decidable (Middle i) := by unfold Middle; infer_instance

theorem incident : ∀ i, ∃ j, Adj i j := by decide +kernel
theorem irreflexive : ∀ i, ¬ Adj i i := by decide +kernel
theorem middle_link : Adj 7 8 := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem core : ∀ i, Middle i ↔
    ¬ Tip i ∧ ∃ j : Id, ∃ k : Id, j ≠ k ∧ ¬ Tip j ∧ ¬ Tip k ∧ Adj i j ∧ Adj i k := by
  intro i
  constructor
  · intro h
    rcases h with rfl|rfl
    · exact ⟨by decide,6,8,by decide +kernel⟩
    exact ⟨by decide,7,9,by decide +kernel⟩
  rintro ⟨a,j,k,b,c,d,e,f⟩
  have key : ∀ i j k : Id, ¬ Tip i → j ≠ k → ¬ Tip j → ¬ Tip k →
      Adj i j → Adj i k → Middle i := by decide +kernel
  exact key i j k a b c d e f

def bill (i j : Id) : ℝ :=
  if Middle i ↔ Middle j then 1/2 else if Tip i ∨ Tip j then 1/4 else (1+r)/4

theorem bill_symm (i j : Id) : bill i j = bill j i := by
  unfold bill
  simp only [iff_comm (a:=Middle i) (b:=Middle j),or_comm (a:=Tip i) (b:=Tip j)]

private theorem forward (e : Id × Id) (h : e ∈ bars) :
    dist (site e.1) (site e.2) = bill e.1 e.2 := by
  simp only [bars,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact arm0
  · exact arm1
  · exact arm2
  · exact arm3
  · exact arm4
  · exact arm5
  · exact arm6
  · exact arm7
  exact arm8

theorem distance {i j : Id} (h : Adj i j) : dist (site i) (site j) = bill i j := by
  rcases h with h|h
  · exact forward (i,j) h
  rw [dist_comm,bill_symm]
  exact forward (j,i) h

theorem vertical {i j : Id} (a : Middle i) (b : Middle j) (adj : Adj i j) :
    (site i).pt.1 = (site j).pt.1 := by
  have k : i ≠ j := by rintro rfl; exact irreflexive _ adj
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | contradiction | simp [site,J₂,J₀]


private def bin : Id → ℕ
  | 0 => 0
  | 1 => 85
  | 2 => 75
  | 3 => 160
  | 4 => 150
  | 5 => 235
  | 6 => 50
  | 7 => 93
  | 8 => 143
  | _ => 185

private theorem interval : ∀ i, (bin i:ℝ) - 1 < 100*(site i).pt.2 ∧
    100*(site i).pt.2 < (bin i:ℝ) + 1 := by
  intro i
  fin_cases i <;> norm_num [bin,site,p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,w,b,c] <;>
    constructor <;> linarith only [r_lo,r_hi]

theorem unique : Function.Injective (fun i => (site i).pt.2) := by
  have sep : ∀ i j, bin i < bin j+2 → bin j < bin i+2 → i=j := by decide +kernel
  intro i j e
  change (site i).pt.2 = (site j).pt.2 at e
  have a : (bin i:ℝ) < bin j + 2 := by linarith only [e,(interval i).1,(interval j).2]
  have b : (bin j:ℝ) < bin i + 2 := by linarith only [e,(interval i).2,(interval j).1]
  exact sep i j (by exact_mod_cast a) (by exact_mod_cast b)

end Skeleton

end Assembly

end
end Oct.Lattice
