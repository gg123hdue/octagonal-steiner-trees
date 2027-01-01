import MarkedCenter

/-!
Projection onto the two triangles, including exact fixing of every old
barycentric representative. The section can therefore be interpolated
between arbitrary points, including whole common edges.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {p : V → Plane} {i j u v : V}

omit [DecidableEq V] in
theorem simplex_restrict {a b : Finset V} {x : V → ℝ} (h : x ∈ simplex b)
    (inc : a ⊆ b) (z : ∀ i ∈ b, i ∉ a → x i = 0) : x ∈ simplex a := by
  refine ⟨h.1,fun i hi => ?_,(sum_subset inc z).trans h.2.2⟩
  by_cases k : i ∈ b
  · exact z i k hi
  · exact h.2.1 i k

namespace ConvexPair

theorem on_patch {x : V → ℝ} (h : x ∈ simplex (vertices (pairPatch i j u v)))
    (z : x u = 0 ∨ x v = 0) : x ∈ realization (pairPatch i j u v) := by
  rcases z with l|r
  · have e : tri i j v ∈ pairPatch i j u v := by simp [pairPatch]
    refine ⟨_,e,simplex_restrict h (in_vertices e) ?_⟩
    intro k hk bad
    simp only [pair_vertices,tri,mem_insert,mem_singleton] at hk bad
    grind
  · have e : tri i j u ∈ pairPatch i j u v := by simp [pairPatch]
    refine ⟨_,e,simplex_restrict h (in_vertices e) ?_⟩
    intro k hk bad
    simp only [pair_vertices,tri,mem_insert,mem_singleton] at hk bad
    grind

theorem project_in (q : ConvexPair p i j u v) {x : V → ℝ}
    (h : x ∈ simplex (vertices (pairPatch i j u v))) :
    project p i j u v x ∈ realization (pairPatch i j u v) := by
  let t := amount p i j u v x
  let w := signed p i j u v
  obtain ⟨wi,wj,wu,wv⟩ := q.signs
  have U : 0 < -w u := neg_pos.mpr wu
  have W : 0 < -w v := neg_pos.mpr wv
  have ht : 0 ≤ t := le_min (div_nonneg (h.1 _) U.le) (div_nonneg (h.1 _) W.le)
  have zu : t * -w u ≤ x u := (le_div_iff₀ U).mp (min_le_left _ _)
  have zv : t * -w v ≤ x v := (le_div_iff₀ W).mp (min_le_right _ _)
  have off : ∀ k, k ∉ vertices (pairPatch i j u v) → w k = 0 := by
    intro k hk
    simp only [pair_vertices,mem_insert,mem_singleton,not_or] at hk
    simp [w,signed,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2]
  apply on_patch
  · refine ⟨?_,?_,?_⟩
    · intro k
      change 0 ≤ x k + t * w k
      by_cases kh : k ∈ vertices (pairPatch i j u v)
      · simp only [pair_vertices,mem_insert,mem_singleton] at kh
        rcases kh with rfl|rfl|rfl|rfl
        · exact add_nonneg (h.1 _) (mul_nonneg ht wi.le)
        · exact add_nonneg (h.1 _) (mul_nonneg ht wj.le)
        · linarith only [zu]
        · linarith only [zv]
      · rw [off k kh,mul_zero,add_zero]
        exact h.1 _
    · intro k hk
      change x k + t * w k = _
      rw [off k hk,h.2.1 _ hk,mul_zero,add_zero]
    · simp only [project,sum_add_distrib,← mul_sum,q.total,h.2.2,mul_zero,add_zero]
  · rcases min_choice (x u / -w u) (x v / -w v) with e|e
    · left
      change t = _ at e
      change x u + t * w u = 0
      linarith only [(eq_div_iff U.ne').mp e]
    · right
      change t = _ at e
      change x v + t * w v = 0
      linarith only [(eq_div_iff W.ne').mp e]

theorem retract (q : ConvexPair p i j u v) (x : Point (pairPatch i j u v)) :
    project p i j u v x.val = x.val := by
  obtain ⟨a,h,hx⟩ := x.property
  obtain ⟨_,_,wu,wv⟩ := q.signs
  have n := q.ne
  have t : amount p i j u v x.val = 0 := by
    unfold amount
    rcases mem_insert.mp h with rfl|e
    · have z := hx.2.1 u (by simp only [tri,mem_insert,mem_singleton]; grind)
      rw [z,zero_div,min_eq_left (div_nonneg (hx.1 _) (neg_pos.mpr wv).le)]
    · rw [mem_singleton.mp e] at hx
      have z := hx.2.1 v (by simp only [tri,mem_insert,mem_singleton]; grind)
      rw [z,zero_div,min_eq_right (div_nonneg (hx.1 _) (neg_pos.mpr wu).le)]
  funext k
  rw [project,t,zero_mul,add_zero]

end ConvexPair
end Oct.Marked
