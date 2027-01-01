import MarkedSwitch

/-!
The convex diagonal flip preserves the orientation on all old outside
edges. Both new faces have strictly positive area. The number of faces
incident with the first endpoint of the old diagonal drops by one.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {i j u v : V}
  {O : Finset V → Finset (V × V)}

def spokes (D : Complex V) (i : V) := D.filter fun a => i ∈ a

namespace Cross

theorem outside (q : Cross D p i j u v) (o : Orientation D p O)
    (f : O (tri i j u) = arrows i j u) (b : O (tri i j v) = arrows j i v)
    {a : Finset V} (ha : a ∈ rest D i j u v) :
    Disjoint (O a) (arrows i v u) ∧ Disjoint (O a) (arrows v j u) := by
  obtain ⟨hd,hn⟩ := mem_sdiff.mp ha
  simp only [mem_insert,mem_singleton,not_or] at hn
  have ok := o.order _ hd
  have h₁ := o.separate _ hd _ q.first hn.2
  have h₂ := o.separate _ hd _ q.second hn.1
  rw [f,disjoint_left] at h₁
  rw [b,disjoint_left] at h₂
  have x : (v,u) ∉ O a := fun h => q.layout.separated ha (ok.ends h)
  have y : (u,v) ∉ O a := fun h => q.layout.separated ha (ok.ends h).symm
  have e : ∀ z ∈ O a, z ∉ arrows i v u ∧ z ∉ arrows v j u := by
    intro z hz
    have no1 := h₁ hz
    have no2 := h₂ hz
    simp only [arrows,mem_insert,mem_singleton] at no1 no2 ⊢
    grind
  exact ⟨disjoint_left.mpr fun _ h => (e _ h).1,disjoint_left.mpr fun _ h => (e _ h).2⟩

theorem signed (q : Cross D p i j u v) (o : Orientation D p O)
    (f : O (tri i j u) = arrows i j u) (b : O (tri i j v) = arrows j i v) : Valid (revised D i j u v) p := by
  let A := tri i v u
  let B := tri v j u
  let O' := fun a => if a=A then arrows i v u else if a=B then arrows v j u else O a
  have ne : A≠B := q.layout.disjoint.2.2
  have dis : Disjoint (arrows i v u) (arrows v j u) := by
    rw [disjoint_left]
    have n := q.convex.ne
    intro x hx hx'
    simp only [arrows,mem_insert,mem_singleton] at hx hx'
    grind
  have left : O' A = arrows i v u := by simp [O']
  have right : O' B = arrows v j u := by simp [O',Ne.symm ne]
  have fixed (a) (h : a ∈ rest D i j u v) : O' a = O a := by
    have l : a ≠ A := fun e => q.layout.disjoint.1 (by subst a;exact h)
    have r : a ≠ B := fun e => q.layout.disjoint.2.1 (by subst a;exact h)
    simp [O',l,r]
  have classify (a) (ha : a ∈ revised D i j u v) : a ∈ rest D i j u v ∨ a=A ∨ a=B := by
    simpa only [revised,mem_union,mem_insert,mem_singleton] using ha
  refine ⟨O',⟨?_,?_⟩⟩
  · intro a ha
    rcases classify a ha with h|rfl|rfl
    · rw [fixed a h]
      exact o.order _ (mem_sdiff.mp h).1
    · exact ⟨i,v,u,rfl,left,q.convex.left.le⟩
    · exact ⟨v,j,u,rfl,right,q.convex.right.le⟩
  · intro a ha c hc diff
    rcases classify a ha with h|rfl|rfl <;> rcases classify c hc with k|rfl|rfl
    · rw [fixed _ h,fixed _ k]
      exact o.separate _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1 diff
    · rw [fixed _ h,left];exact (q.outside o f b h).1
    · rw [fixed _ h,right];exact (q.outside o f b h).2
    · rw [left,fixed _ k];exact (q.outside o f b k).1.symm
    · exact (diff rfl).elim
    · rw [left,right];exact dis
    · rw [right,fixed _ k];exact (q.outside o f b k).2.symm
    · rw [right,left];exact dis.symm
    · exact (diff rfl).elim

theorem positive (q : Cross D p i j u v) (h : Positive D p) :
    Positive (revised D i j u v) p := by
  obtain ⟨O,o⟩ := h.valid q.disk
  have g := q.same.disk
  have vld : Valid (revised D i j u v) p := by
    rcases o.pair (i:=i) (j:=j) (u:=u) (v:=v) q.disk q.first q.second q.layout.different
      rfl rfl with ⟨a,b,_⟩|⟨_,_,bad,_⟩
    · exact q.signed o a b
    · rw [turn_rev] at bad
      exact (not_le.mpr q.convex.first (neg_nonneg.mp bad)).elim
  apply vld.positive g
  intro a ha
  have n := g.card _ ha
  rcases mem_union.mp ha with old|new
  · exact h.not_flat q.disk a (mem_sdiff.mp old).1
  · rcases mem_insert.mp new with rfl|e
    · exact fun z => q.convex.left.ne' ((flat_iff p n (i:=i) (j:=v) (k:=u) rfl).mp z)
    · exact fun z => q.convex.right.ne' ((flat_iff p n (i:=v) (j:=j) (k:=u)
        (mem_singleton.mp e)).mp z)

theorem descent (q : Cross D p i j u v) :
    (spokes (revised D i j u v) i).card < (spokes D i).card := by
  let R := spokes (rest D i j u v) i
  have a : tri i j v ∉ R := by simp [R,spokes,rest]
  have b : tri i j u ∉ insert (tri i j v) R := by
    simp [q.layout.different,R,spokes,rest]
  have old : insert (tri i j u) (insert (tri i j v) R) ⊆ spokes D i := by
    refine insert_subset (mem_filter.mpr ⟨q.first,by simp [tri]⟩)
      (insert_subset (mem_filter.mpr ⟨q.second,by simp [tri]⟩) ?_)
    exact filter_subset_filter _ sdiff_subset
  have new : spokes (revised D i j u v) i ⊆ insert (tri i v u) R := by
    intro t ht
    obtain ⟨f,k⟩ := mem_filter.mp ht
    rcases mem_union.mp f with r|n
    · exact mem_insert_of_mem (mem_filter.mpr ⟨r,k⟩)
    · rcases mem_insert.mp n with rfl|e
      · exact mem_insert_self _ _
      · rw [mem_singleton.mp e] at k
        have d := q.convex.ne
        simp only [tri,mem_insert,mem_singleton] at k
        grind
  have lo := card_le_card old
  rw [card_insert_of_notMem b,card_insert_of_notMem a] at lo
  exact lt_of_le_of_lt ((card_le_card new).trans (card_insert_le _ _))
    (lt_of_lt_of_le (Nat.lt_succ_self _) lo)

end Cross
end Oct.Marked
