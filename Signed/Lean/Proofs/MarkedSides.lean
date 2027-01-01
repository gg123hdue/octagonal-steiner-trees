import MarkedNormal

/-!
A combinatorial cut along a diagonal. Assign every later triangle to the
side of its parent. The intersection of the two vertex sets cannot grow,
because every newly inserted vertex is fresh in the entire polygon.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D B U W : Complex V}
  {a b e : Finset V} {p : V → Plane} {v : V}

theorem Grows.finish (g : Grows B D) (start : Polygon B) (mesh : TriMesh D) :
    Polygon D := by
  have keep : KeepsBoundary B B := ⟨rfl,fun _ _ h => h⟩
  have h := (g.rebuild mesh start keep).1
  rwa [sdiff_union_of_subset g.incl] at h

theorem Valid.restrict (h : Valid D p) (k : B ⊆ D) : Valid B p := by
  obtain ⟨O,o⟩ := h
  exact ⟨O,⟨fun _ hx => o.order _ (k hx),fun _ hx _ hy => o.separate _ (k hx) _ (k hy)⟩⟩

theorem ear_vertices (ha : a ∈ D) (inc : e ⊆ a) :
    vertices (insert (insert v e) D) = insert v (vertices D) := by
  rw [vertices_add]
  have sub := inc.trans (in_vertices ha)
  ext i
  simp only [mem_insert,mem_union]
  grind

theorem Grows.partition (h : Grows (U ∪ W) D) :
    ∃ L R, D = L ∪ R ∧ Grows U L ∧ Grows W R ∧
      vertices L ∩ vertices R = vertices U ∩ vertices W := by
  induction h with
  | same => exact ⟨U,W,rfl,.same,.same,rfl⟩
  | @more D a e v _ ha he inc fr ih =>
    obtain ⟨L,R,eq,l,r,both⟩ := ih
    subst D
    rw [union_vertices,mem_union,not_or] at fr
    rcases mem_union.mp ha with z|z
    · refine ⟨_,_,?_,.more l z he inc fr.1,r,?_⟩
      · ext t;simp
      · rw [ear_vertices z inc,← both]
        ext t
        simp only [mem_inter,mem_insert]
        grind
    · refine ⟨_,_,?_,l,.more r z he inc fr.2,?_⟩
      · ext t;simp
      · rw [ear_vertices z inc,← both]
        ext t
        simp only [mem_inter,mem_insert]
        grind

structure Sides (D : Complex V) (e : Finset V) (L R : Complex V) : Prop where
  cover : D = L ∪ R
  left : Polygon L
  right : Polygon R
  joint : vertices L ∩ vertices R = e
  first : ∃ a ∈ L, e ⊆ a
  last : ∃ b ∈ R, e ⊆ b
  smaller : (vertices L).card < (vertices D).card ∧ (vertices R).card < (vertices D).card

theorem small_side (e : Finset V) (he : e.card=2) (cov : D = U ∪ W)
    (joint : vertices U ∩ vertices W = e) (hb : b ∈ W) (cb : b.card=3) :
    (vertices U).card < (vertices D).card := by
  apply card_lt_card
  have l : U ⊆ D := by rw [cov];exact subset_union_left
  have r : W ⊆ D := by rw [cov];exact subset_union_right
  refine ⟨vertex_mono l,fun rev => ?_⟩
  have sub : b ⊆ e := by
    rw [← joint]
    exact subset_inter ((in_vertices (r hb)).trans rev) (in_vertices hb)
  have := card_le_card sub
  omega

theorem Polygon.sides (g : Polygon D) (ha : a ∈ D) (he : e.card=2) (inc : e ⊆ a)
    (internal : ¬ Rim D e) : ∃ L R, Sides D e L R := by
  obtain ⟨b,hb,eb,ne⟩ : ∃ b ∈ D, e ⊆ b ∧ b ≠ a := by
    by_contra! no
    exact internal ⟨a,ha,inc,no⟩
  have base : Grows ({a} ∪ {b}) D := by
    simpa using g.root_pair hb ha he eb inc
  obtain ⟨L,R,cov,l,r,j⟩ := base.partition
  have left : Polygon L := l.finish (.start (g.card _ ha)) (g.mesh.subset
    (by rw [cov];exact subset_union_left))
  have right : Polygon R := r.finish (.start (g.card _ hb)) (g.mesh.subset
    (by rw [cov];exact subset_union_right))
  have hit : a ∩ b = e := by
    have k : e ⊆ a ∩ b := subset_inter inc eb
    apply (eq_of_subset_of_card_le k ?_).symm
    by_contra! gt
    have eq1 : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left (by
      rw [g.card _ ha];omega)
    have eq2 : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right (by
      rw [g.card _ hb];omega)
    exact ne (eq2.symm.trans eq1)
  have eq : vertices L ∩ vertices R = e := j.trans (by simpa [vertices] using hit)
  have hl : a ∈ L := l.incl (mem_singleton_self _)
  have hr : b ∈ R := r.incl (mem_singleton_self _)
  refine ⟨L,R,cov,left,right,eq,⟨_,hl,inc⟩,⟨_,hr,eb⟩,small_side e he cov eq hr (g.card _ hb),?_⟩
  exact small_side e he (cov.trans (union_comm L R)) ((inter_comm _ _).trans eq) hl (g.card _ ha)

end Oct.Marked
