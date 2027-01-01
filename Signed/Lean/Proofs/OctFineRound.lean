import OctFineMean
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof.Fine
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


def rounded (x : ℝ) : ℤ := ⌈x-1/2⌉

theorem round_bound (x : ℝ) : |x-rounded x| ≤ 1/2 := by
  unfold rounded
  rw [abs_le]
  constructor <;> linarith [Int.le_ceil (x-1/2),Int.ceil_lt_add_one (x-1/2)]

theorem round_formula {a : ℝ} (lo : 0 ≤ a) (hi : a < 1) (x : ℝ) :
    (rounded (x+(1/2-a)):ℝ) = (⌊x⌋:ℝ)+level a x := by
  have dx := Int.floor_add_fract x
  unfold rounded level
  by_cases h : a < Int.fract x
  · have eq : ⌈x+(1/2-a)-1/2⌉ = ⌊x⌋+1 := by
      rw [Int.ceil_eq_iff,Int.cast_add,Int.cast_one]
      constructor <;> linarith [Int.fract_lt_one x]
    rw [eq,Int.cast_add,Int.cast_one,ite_eq_left h]
  have eq : ⌈x+(1/2-a)-1/2⌉ = ⌊x⌋ := by
    rw [Int.ceil_eq_iff]
    constructor <;> linarith [Int.fract_nonneg x]
  rw [eq,ite_eq_right h,add_zero]

theorem total_mono (E : List (ℝ × ℝ)) {g : ℝ → ℝ} (h : Monotone g) :
    total E g = (E.map fun e => |g e.1-g e.2|).sum := by
  unfold total
  congr 1
  apply List.map_congr_left
  intro e _
  rcases le_total e.1 e.2 with m|m
  · rw [max_eq_right m,min_eq_left m,abs_of_nonpos (sub_nonpos.mpr (h m)),neg_sub]
  rw [max_eq_left m,min_eq_right m,abs_of_nonneg (sub_nonneg.mpr (h m))]

/-- A single translate controls the sum on the entire list. -/
theorem round_list (E : List (ℝ × ℝ)) :
    ∃ h : ℝ, (E.map fun e => |(rounded (e.1+h):ℝ) - (rounded (e.2+h):ℝ)|).sum ≤
      (E.map fun e => |e.1-e.2|).sum := by
  let U := (E.toFinset.biUnion (fun e => ({Int.fract e.1,Int.fract e.2} : Finset ℝ))).filter (0 < ·)
  have fit (x : ℝ) (hx : x ∈ U) : 0 < x ∧ x < 1 := by
    obtain ⟨m,z⟩ := mem_filter.mp hx
    obtain ⟨e,_,h⟩ := mem_biUnion.mp m
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> exact ⟨z,Int.fract_lt_one _⟩
  have all (e) (he : e ∈ E) (x : ℝ) (hx : x=e.1 ∨ x=e.2) (pos : 0 < Int.fract x) :
      Int.fract x ∈ U := by
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr he,?_⟩,pos⟩
    rcases hx with rfl|rfl <;> simp
  obtain ⟨a,lo,hi,bound⟩ := level_mean E U le_rfl zero_lt_one fit all
  rw [sub_zero,one_mul] at bound
  let f := fun x : ℝ => (rounded (x+(1/2-a)):ℝ)
  let u := fun x : ℝ => (⌊x⌋:ℝ)
  have mono : Monotone f := by
    intro x y h
    apply Int.cast_le.mpr
    apply Int.ceil_mono
    linarith
  have a1 : total E f = 1*total E u+total E (level a) :=
    total_linear (fun _ _ x _ => by rw [one_mul];exact round_formula lo hi x)
  have a2 : total E id = 1*total E u+total E (tail 0) := by
    apply total_linear
    intro e _ x _
    rw [one_mul,tail,sub_zero,max_eq_left (Int.fract_nonneg _)]
    exact (Int.floor_add_fract x).symm
  refine ⟨1/2-a,?_⟩
  have res : total E f ≤ total E id := by linarith only [a1,a2,bound]
  rw [total_mono _ mono,total_mono _ monotone_id] at res
  exact res

end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.round_list
