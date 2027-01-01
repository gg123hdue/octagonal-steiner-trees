import MarkedZero
/-!
A boundary triangle has two arms. An empty arm is retained as one
segment. Rooting the polygon at the given triangle lets us assign all
later ears without invoking a Jordan-curve or embedding assertion.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D L R : Complex V} {a s e : Finset V}
  {p : V → Plane} {i j v w : V}

def arm (e : Finset V) (L : Complex V) : Complex V := if L=∅ then {e} else L

def Arm (e : Finset V) (L : Complex V) : Prop :=
  L=∅ ∨ Polygon L ∧ ∃ a ∈ L, e ⊆ a

theorem Arm.support (h : Arm e L) : vertices (arm e L) = e ∪ vertices L := by
  rcases h with rfl|⟨_,a,ha,sub⟩
  · simp [arm,vertices]
  · have ne : L≠∅ := ne_empty_iff_nonempty.mpr ⟨a,ha⟩
    rw [arm,ite_eq_right ne,union_eq_right.mpr (sub.trans (in_vertices ha))]

theorem Arm.has (h : Arm e L) : ∃ a ∈ arm e L, e ⊆ a := by
  rcases h with rfl|⟨_,a,ha,sub⟩
  · exact ⟨e,by simp [arm],Subset.refl _⟩
  · exact ⟨a,by simpa [arm,ne_empty_iff_nonempty.mpr (show L.Nonempty from ⟨a,ha⟩)] using ha,sub⟩

theorem Arm.edge (h : Arm e L) : e ⊆ vertices (arm e L) := by
  rw [h.support]
  exact subset_union_left

theorem Arm.piece (h : Arm e L) (he : e.card=2) (sub : L ⊆ D)
    (g : Valid D p) : Piece (arm e L) p := by
  rcases h with rfl|⟨d,a,ha,_⟩
  · exact Or.inr ⟨e,he,by simp [arm]⟩
  · have ne : L≠∅ := ne_empty_iff_nonempty.mpr ⟨a,ha⟩
    rw [arm,ite_eq_right ne]
    exact Or.inl ⟨d,g.restrict sub⟩

theorem Arm.extend (h : Arm e L) (hs : s.card=2) (fr : w ∉ vertices (arm e L))
    (m : TriMesh (insert (insert w s) L)) (side : s=e ∨ ∃ a ∈ L, s ⊆ a) :
    Arm e (insert (insert w s) L) := by
  have new := m.size _ (mem_insert_self _ _)
  rcases h with rfl|⟨g,a,ha,inc⟩
  · have eq := side.resolve_right (by simp)
    subst s
    exact Or.inr ⟨.start new,_,mem_insert_self _ _,subset_insert _ _⟩
  · obtain ⟨b,hb,k⟩ : ∃ b ∈ L, s ⊆ b := by
      rcases side with rfl|t
      · exact ⟨_,ha,inc⟩
      · exact t
    have fw : w ∉ vertices L := by
      have ne : L≠∅ := ne_empty_iff_nonempty.mpr ⟨a,ha⟩
      simpa [arm,ne] using fr
    obtain ⟨c,hc,cs,rim⟩ := m.was_rim hb hs k fw
    exact Or.inr ⟨.ear g hc hs cs rim fw,a,mem_insert_of_mem ha,inc⟩

structure Fork (D : Complex V) (i j v : V) (L R : Complex V) : Prop where
  cover : D = insert (tri i j v) (L ∪ R)
  left : Arm {i,v} L
  right : Arm {j,v} R
  joint : vertices (arm {i,v} L) ∩ vertices (arm {j,v} R) = {v}

namespace Fork
theorem swap (h : Fork D i j v L R) : Fork D j i v R L :=
  ⟨by rw [tri_switch i j v,union_comm R L];exact h.cover,h.right,h.left,
    by rw [inter_comm];exact h.joint⟩

theorem sub (h : Fork D i j v L R) : L ⊆ D ∧ R ⊆ D := by
  rw [h.cover]
  exact ⟨subset_union_left.trans (subset_insert _ _),subset_union_right.trans (subset_insert _ _)⟩

theorem support (h : Fork D i j v L R) :
    vertices D = vertices (arm {i,v} L) ∪ vertices (arm {j,v} R) := by
  rw [h.cover,vertices_add,union_vertices,h.left.support,h.right.support]
  ext x
  simp only [mem_union,tri,mem_insert,mem_singleton]
  grind

theorem extend (h : Fork D i j v L R) (hs : s.card=2) (fr : w ∉ vertices D)
    (m : TriMesh (insert (insert w s) D)) (side : s={i,v} ∨ ∃ a ∈ L, s ⊆ a) :
    Fork (insert (insert w s) D) i j v (insert (insert w s) L) R := by
  rw [h.support,mem_union,not_or] at fr
  have more := h.left.extend hs fr.1 (m.subset (insert_subset_insert _ h.sub.1)) side
  refine ⟨?_,more,h.right,?_⟩
  · rw [h.cover];ext;simp;grind
  · have lo : s ⊆ vertices (arm {i,v} L) := by
      rw [h.left.support]
      rcases side with rfl|⟨a,ha,sub⟩
      · exact subset_union_left
      · exact (sub.trans (in_vertices ha)).trans subset_union_right
    apply Eq.trans _ h.joint
    rw [more.support,vertices_add]
    rw [h.left.support] at lo ⊢
    ext x
    have lx : x ∈ s → x ∈ ({i,v} : Finset V) ∪ vertices L := fun m => lo m
    have fw : w ∉ vertices (arm {j,v} R) := fr.2
    simp only [mem_inter,mem_union,mem_insert] at lx ⊢
    grind

end Fork

theorem two_of_three {s : Finset V} (hs : s.card=2) (inc : s ⊆ tri i j v) :
    s = {i,j} ∨ s={i,v} ∨ s={j,v} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hs
  have hx := inc (mem_insert_self _ _)
  have hy := inc (mem_insert_of_mem (mem_singleton_self _))
  simp only [tri,mem_insert,mem_singleton] at hx hy
  grind [pair_comm]

theorem Grows.fork (g : Grows {tri i j v} D) (m : TriMesh D)
    (rim : ∀ a ∈ D, ({i,j} : Finset V) ⊆ a → a = tri i j v) :
    ∃ L R, Fork D i j v L R := by
  have n := three_distinct (i:=i) (j:=j) (k:=v) (m.size _ (g.incl (mem_singleton_self _))) rfl
  induction g with
  | same =>
    refine ⟨∅,∅,by simp,Or.inl rfl,Or.inl rfl,?_⟩
    ext x
    simp [arm,vertices];grind
  | @more D a s w prev ha hs inc fr ih =>
    obtain ⟨L,R,h⟩ := ih (m.subset (subset_insert _ _))
      (fun _ ht => rim _ (mem_insert_of_mem ht))
    have h' : a=tri i j v ∨ a ∈ L ∨ a ∈ R := by
      simpa only [h.cover,mem_insert,mem_union] using ha
    rcases h' with eq|l|r
    · subst a
      rcases two_of_three hs inc with eq|l|r
      · subst s
        have e := rim _ (mem_insert_self _ _) (subset_insert _ _)
        exact (new_face fr _ (e.symm ▸ ha)).elim
      · exact ⟨_,_,h.extend hs fr m (Or.inl l)⟩
      · exact ⟨_,_,(h.swap.extend hs fr m (Or.inl r)).swap⟩
    · exact ⟨_,_,h.extend hs fr m (Or.inr ⟨_,l,inc⟩)⟩
    · exact ⟨_,_,(h.swap.extend hs fr m (Or.inr ⟨_,r,inc⟩)).swap⟩

theorem Polygon.fork (g : Polygon D) (ha : tri i j v ∈ D) (r : Rim D {i,j}) :
    ∃ L R, Fork D i j v L R := by
  obtain ⟨a,_,_,u⟩ := r
  have eq : tri i j v=a := u _ ha (by rw [← tri_ends];exact subset_insert _ _)
  subst a
  exact (g.root_at ha).fork g.mesh u

end Oct.Marked
