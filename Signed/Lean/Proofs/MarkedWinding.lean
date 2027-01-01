import MarkedQuad

/-!
A flat flip preserves orientation even when both areas are zero. The four
outer directed sides persist. The new interior directed edges uv and vu
could not occur in the context, by rerooting at the old pair.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {i j u v : V} {t : ℝ}
  {O : Finset V → Finset (V × V)}

theorem Cycle.ends {a : Finset V} {L : Finset (V × V)} (g : Cycle p a L)
    {x y : V} (he : (x,y) ∈ L) : x ∈ a ∧ y ∈ a := by
  obtain ⟨i,j,k,rfl,rfl,_⟩ := g
  simp only [arrows,mem_insert,mem_singleton,Prod.mk.injEq] at he
  simp only [mem_insert,mem_singleton]
  grind

namespace Quad

theorem outside (q : Quad D p i j u v t) (o : Orientation D p O)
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
  have x : (v,u) ∉ O a := fun h => q.separated ha (ok.ends h)
  have y : (u,v) ∉ O a := fun h => q.separated ha (ok.ends h).symm
  have e : ∀ z ∈ O a, z ∉ arrows i v u ∧ z ∉ arrows v j u := by
    intro z hz
    have no1 := h₁ hz
    have no2 := h₂ hz
    simp only [arrows,mem_insert,mem_singleton] at no1 no2 ⊢
    grind
  exact ⟨disjoint_left.mpr fun _ h => (e _ h).1,disjoint_left.mpr fun _ h => (e _ h).2⟩

theorem signed (q : Quad D p i j u v t) (o : Orientation D p O)
    (f : O (tri i j u) = arrows i j u) (b : O (tri i j v) = arrows j i v)
    (pos : 0 ≤ turn (p i) (p j) (p u)) : Valid (revised D i j u v) p := by
  let A := tri i v u
  let B := tri v j u
  let O' := fun a => if a=A then arrows i v u else if a=B then arrows v j u else O a
  have ne : A≠B := q.disjoint.2.2
  have dis : Disjoint (arrows i v u) (arrows v j u) := by
    rw [disjoint_left]
    have n := q.ne
    intro x hx hx'
    simp only [arrows,mem_insert,mem_singleton] at hx hx'
    grind
  have left : O' A = arrows i v u := by simp [O']
  have right : O' B = arrows v j u := by simp [O',Ne.symm ne]
  have fixed (a) (h : a ∈ rest D i j u v) : O' a = O a := by
    have l : a ≠ A := fun e => q.disjoint.1 (by subst a;exact h)
    have r : a ≠ B := fun e => q.disjoint.2.1 (by subst a;exact h)
    simp [O',l,r]
  have classify (a) (ha : a ∈ revised D i j u v) : a ∈ rest D i j u v ∨ a=A ∨ a=B := by
    simpa only [revised,mem_union,mem_insert,mem_singleton] using ha
  refine ⟨O',⟨?_,?_⟩⟩
  · intro a ha
    rcases classify a ha with h|rfl|rfl
    · rw [fixed a h]
      exact o.order _ (mem_sdiff.mp h).1
    · refine ⟨i,v,u,rfl,left,?_⟩
      rw [q.on_side,turn_mid]
      exact mul_nonneg q.between.1.le pos
    · refine ⟨v,j,u,rfl,right,?_⟩
      rw [q.on_side,turn_end]
      exact mul_nonneg (sub_nonneg.mpr q.between.2.le) pos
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

theorem valid (q : Quad D p i j u v t) (h : Valid D p) : Valid (revised D i j u v) p := by
  obtain ⟨O,o⟩ := h
  rcases o.pair (i:=i) (j:=j) (u:=u) (v:=v) q.disk q.first q.second q.different rfl rfl with
      ⟨a,b,pos,_⟩ | ⟨a,b,pos,_⟩
  · exact q.signed o a b pos
  · rw [← revised_rev]
    exact q.rev.signed o ((congrArg O (tri_switch _ _ _)).trans a)
      ((congrArg O (tri_switch _ _ _)).trans b) pos

end Quad
end Oct.Marked
