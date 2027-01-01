import OctFlipAxis

/-! A flip chosen at a collinear face persists on a whole
neighbourhood of weakly oriented drawings. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Marked
open Finset Filter Oct.Motion
open Oct.Extremal (dev)
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {p : V → XY}
  {i j u v : V} {t : ℝ}

theorem revised_swap (D : Complex V) (i j u v : V) :
    revised D i j v u = revised D i j u v := by
  have a : tri i u v = tri i v u := by ext; simp [tri]; grind
  have b : tri u j v = tri v j u := by ext; simp [tri]; grind
  rw [revised,revised,rest,rest,a,b,pair_comm (tri i j u)]

theorem Cross.inverse (q : Cross D (dev p) i j u v) :
    Thread (revised D i j u v) D p := by
  have rev : Cross (revised D i j u v) (dev p) u v j i := by
    refine ⟨q.same.disk,?_,?_,q.convex.reverse⟩
    · rw [show tri u v j = tri v j u from (tri_shift _ _ _).symm]
      exact q.layout.new_second
    · rw [show tri u v i = tri i v u by ext;simp [tri];grind]
      exact q.layout.new_first
  have back := rev.thread
  suffices eq : revised (revised D i j u v) u v j i = D by rwa [eq] at back
  let R := rest D i j u v
  have old : R ∪ pairPatch i j u v = D :=
    sdiff_union_of_subset (insert_subset q.second (singleton_subset_iff.mpr q.first))
  have cancel : rest (revised D i j u v) u v j i = R := by
    change (R ∪ {tri i v u,tri v j u}) \ pairPatch u v j i = R
    rw [Cross.new_patch]
    have n1 : tri i v u ∉ R := q.layout.disjoint.1
    have n2 : tri v j u ∉ R := q.layout.disjoint.2.1
    apply Finset.ext
    intro z
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [revised,cancel,←Cross.new_patch]
  have patches : pairPatch j i v u = pairPatch i j u v := by
    rw [pairPatch,pairPatch,tri_switch i j u,tri_switch i j v,pair_comm (tri i j u)]
  rw [patches,old]

theorem Cross.allowed (q : Cross D (dev p) i j u v) (h : Valid D (dev p)) :
    Valid (revised D i j u v) (dev p) := by
  obtain ⟨O,o⟩ := h
  rcases o.pair (i:=i) (j:=j) (u:=u) (v:=v) q.disk q.first q.second q.layout.different
    rfl rfl with ⟨a,b,_⟩|⟨_,_,bad,_⟩
  · exact q.signed o a b
  · rw [turn_rev] at bad
    exact (not_le.mpr q.convex.first (neg_nonneg.mp bad)).elim

end Oct.Marked
