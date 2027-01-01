import MarkedBend
/-!
A boundary flat side splits the violation into smaller pieces. Both
outer arms can be empty, in which case both pieces are single segments.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {D L R : Complex V} {p : V → Plane} {i j v : V} {t α : ℝ}
  {m : ℕ} {f : Plane → E}

namespace Fork

theorem miss (h : Fork D i j v L R) (jv : j≠v) :
    j ∉ vertices (arm {i,v} L) := by
  intro hj
  have onRight : j ∈ vertices (arm {j,v} R) := h.right.edge (mem_insert_self _ _)
  have z := mem_inter.mpr ⟨hj,onRight⟩
  rw [h.joint] at z
  exact jv (mem_singleton.mp z)

theorem shorter (h : Fork D i j v L R) (jv : j≠v) :
    (vertices (arm {i,v} L)).card < (vertices D).card := by
  rw [h.support]
  apply card_lt_card
  exact ⟨subset_union_left,fun k => h.miss jv (k (mem_union_right _
    (h.right.edge (mem_insert_self _ _))))⟩

theorem seam (h : Fork D i j v L R) (p : V → Plane) :
    Seam (arm {i,v} L) (arm {j,v} R) p v := by
  obtain ⟨a,ha,s⟩ := h.left.has
  obtain ⟨b,hb,u⟩ := h.right.has
  refine ⟨h.left.edge (by simp),h.right.edge (by simp),?_,?_,?_⟩
  · rw [h.joint];exact ⟨a,ha,singleton_subset_iff.mpr (s (by simp))⟩
  · rw [h.joint];exact ⟨b,hb,singleton_subset_iff.mpr (u (by simp))⟩
  · rw [h.joint]
    intro x hx
    rw [mem_singleton.mp hx]

theorem swap_bend (h : Fork D i j v L R) (b : Bend p i j v t) :
    Swap (L ∪ R) {tri i j v} (bent i j v) p := by
  refine ⟨?_,b.region_eq,?_,?_⟩
  · ext z
    simp [vertices,bent,tri]
    grind
  · intro a ha c hc
    rw [mem_singleton.mp hc]
    rcases mem_union.mp ha with l|r
    · have jn : j ∉ a := by
        intro k
        apply h.miss b.jv
        rw [h.left.support]
        exact mem_union_right _ (in_vertices l k)
      refine ⟨_,mem_insert_self _ _,?_⟩
      intro x hx
      simp only [tri,mem_inter,mem_insert,mem_singleton] at hx ⊢
      grind
    · have inot : i ∉ a := by
        intro k
        apply h.swap.miss b.iv
        rw [h.right.support]
        exact mem_union_right _ (in_vertices r k)
      refine ⟨_,mem_insert_of_mem (mem_singleton_self _),?_⟩
      intro x hx
      simp only [tri,mem_inter,mem_insert,mem_singleton] at hx ⊢
      grind
  · intro a _ c hc
    refine ⟨_,mem_singleton_self _,inter_subset_right.trans ?_⟩
    rcases mem_insert.mp hc with rfl|eq
    · unfold tri;grind
    · rw [mem_singleton.mp eq];unfold tri;grind

theorem arms_cover (h : Fork D i j v L R) :
    Covers (arm {i,v} L ∪ arm {j,v} R) ((L ∪ R) ∪ bent i j v) := by
  have keep (a : Finset V) (X : Complex V) : X ⊆ arm a X := by
    by_cases z : X=∅
    · simp [z]
    · simp [arm,z]
  intro c hc
  rcases mem_union.mp hc with old|seg
  · exact ⟨_,union_subset_union (keep _ _) (keep _ _) old,Subset.refl _⟩
  · rcases mem_insert.mp seg with rfl|eq
    · obtain ⟨a,ha,k⟩ := h.left.has
      exact ⟨a,mem_union_left _ ha,k⟩
    · rw [mem_singleton.mp eq]
      obtain ⟨a,ha,k⟩ := h.right.has
      exact ⟨a,mem_union_right _ ha,k⟩

theorem cover_arms (L R : Complex V) (i j v : V) :
    Covers ((L ∪ R) ∪ bent i j v) (arm {i,v} L ∪ arm {j,v} R) := by
  intro c hc
  refine ⟨c,?_,Subset.refl _⟩
  simp only [arm,bent,mem_union,mem_insert,mem_singleton] at hc ⊢
  split_ifs at hc <;> grind

theorem reduce_bend (h : Fork D i j v L R) (g : Polygon D) (ok : Valid D p)
    (b : Bend p i j v t) (nn : 0 ≤ α) (bad : Violation D p f α m) :
    Smaller D p f α m := by
  have left := h.left.piece (by simp [b.iv]) h.sub.1 ok
  have right := h.right.piece (by simp [b.jv]) h.sub.2 ok
  have cut := h.seam p
  have solid := cut.solid left.solid right.solid
  have alt := (cover_arms L R i j v).solid h.arms_cover solid
  have old := g.solid p
  have d : D = (L ∪ R) ∪ {tri i j v} := by rw [h.cover];ext;simp
  rw [d] at old bad
  have u := (h.swap_bend b).forward old alt (single_chord _ _ _) b.chord nn bad
  have w := h.arms_cover.violation (cover_arms L R i j v) alt nn u
  rcases cut.violation left.solid right.solid nn w with x|y
  · exact ⟨_,left,h.shorter b.jv,x⟩
  · exact ⟨_,right,h.swap.shorter b.iv,y⟩

end Fork

theorem flat_smaller (g : Polygon D) (ok : Valid D p) (nn : 0 ≤ α)
    (bad : Violation D p f α m) (rim : FlatRim D p) : Smaller D p f α m := by
  obtain ⟨i,j,v,h,r,t,ht,e⟩ := rim
  obtain ⟨L,R,cut⟩ := g.fork h r
  obtain ⟨ij,iv,jv⟩ := three_distinct (i:=i) (j:=j) (k:=v) (g.card _ h) rfl
  exact cut.reduce_bend g ok (t:=t) ⟨ij,iv,jv,ht,e⟩ nn bad

end Oct.Marked
