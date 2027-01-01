import OctDartsPrice
import OctDartsHalves

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop

def added : Extra :=
  ⟨4,9,(-178,126),(-57,52),((-2256,512),(592,944))⟩

def includedSites (s : Bool) : List ℕ := if s then tips else [0,1,3,4,5]

def targets11 (s : Bool) : List Pair :=
  (if s then [added.v] else []) ++ tips.map (digit 10 2 (!s))

def omitted := sample2 10 2

theorem match_eleven (s : Bool) (j : ℕ) (h : j ∈ includedSites s) :
    ∃ z ∈ part (build2 omitted 10 2 (!s)), errorAt omitted 10 2 z s j ≤ 102 := by
  have all : (includedSites s).all (fun i => (targets11 s).any (fun v =>
      below (digit 10 2 s i - v) (prod (sint 16) (sint 102)))) = true := by
    cases s <;> decide +kernel
  obtain ⟨v,hv,n⟩ := List.any_eq_true.mp (List.all_eq_true.mp all j h)
  refine ⟨point16 v,?_,?_⟩
  · rw [targets11,List.mem_append] at hv
    change point16 v ∈ part (tile 10 2 (!s))
    rcases hv with hv|hv
    · cases s
      · simp at hv
      simp at hv
      subst v
      exact includes (g:=10) (i:=2) (s:=false) (u:=added) (by decide +kernel)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
    exact inside 10 2 (!s) (by simp [tips] at hk; simp [allVertices];omega)
  rw [errorAt,omitted,build_sample,realizes]
  simpa using near_one n

theorem corners_omitted : probes omitted 10 2 102 := by
  intro s j m
  exact match_eleven s j (by cases s <;> simp [required,corners,tips,includedSites] at m ⊢ <;> omega)

theorem beyond_omitted (j : ℕ) (h : j ∈ tips) : 102 < separationAt omitted 10 2 j := by
  have sp : specialCell 10 2 := by simp [specialCell]
  have hi := (one_lt_div (positive 10 2)).mp (greater sp)
  have cur := hi.trans_le (prices sp _ h)
  rw [show val (value 10 2).d=102 by norm_num [value,val]] at cur
  exact cur

theorem missing (z : Plane) (hz : z ∈ part (build2 omitted 10 2 true)) :
    102 < errorAt omitted 10 2 z false 2 := by
  by_contra! le
  have pass : probes omitted 6 2 102 := by
    intro s j m
    by_cases h : s=false ∧ j=2
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨z,hz,le⟩
    exact match_eleven s j (by cases s <;> simp [required,corners,tips,includedSites] at m h ⊢ <;> omega)
  obtain ⟨j,hj,u⟩ := (test_bound (.inl ⟨by decide,by decide⟩) (by norm_num) pass).1
  rw [unit_case (by simp [specialCell]),one_mul] at u
  exact (beyond_omitted j hj).not_ge u

end Oct.One.Darts
#print axioms Oct.One.Darts.corners_omitted
#print axioms Oct.One.Darts.missing
