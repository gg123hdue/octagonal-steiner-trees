import MarkedBoundary
import MarkedSwap

/-!
The combinatorics of changing one internal diagonal. Three old vertices
form a face a. Two of them form the diagonal s. The opposite vertex v
belongs to the second triangle.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {a s : Finset V} {v : V}

structure Hinge (a s : Finset V) (v : V) : Prop where
  tri : a.card=3
  two : s.card=2
  inc : s ⊆ a
  fresh : v ∉ a

theorem Hinge.apex (h : Hinge a s v) : ∃ u ∉ s, insert u s = a :=
  exists_eq_insert_iff.mpr ⟨h.inc,by rw [h.tri,h.two]⟩

theorem Hinge.old (h : Hinge a s v) : Polygon (flap a s v) := by
  exact .ear (.start h.tri) (mem_singleton_self _) h.two h.inc
    (fun _ ht _ => mem_singleton.mp ht) (by simpa [vertices] using h.fresh)

theorem Hinge.new (h : Hinge a s v) : Polygon (splitAt {a} s v) := by
  obtain ⟨u,hu,rfl⟩ := h.apex
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp h.two
  have hv := h.fresh
  simp only [mem_insert,mem_singleton,not_or] at hu hv
  let t : Finset V := {v,u}
  have eq : splitAt {insert u {i,j}} {i,j} v = flap (insert j t) t i := by
    have e₁ : (insert u ({i,j}:Finset V)).erase i = {u,j} := by
      ext x; simp;grind
    have e₂ : (insert u ({i,j}:Finset V)).erase j = {u,i} := by
      ext x; simp;grind
    have k : ({i,j} : Finset V) ⊆ insert u {i,j} := subset_insert _ _
    simp only [splitAt,singleton_biUnion,k,ite_true,image_insert,image_singleton,e₁,e₂,flap,t]
    have a : ({v,u,j} : Finset V) = {j,v,u} := by ext; simp;grind
    have b : ({v,u,i} : Finset V) = {i,v,u} := by ext; simp;grind
    rw [a,b,pair_comm]
  rw [eq]
  have hj : j ∉ t := by simp [t,Ne.symm hv.2.2,Ne.symm hu.2]
  have ct : t.card = 2 := by simp [t,hv.1]
  have hi : i ∉ insert j t := by simp [t,ne,Ne.symm hv.2.1,Ne.symm hu.1]
  exact (Hinge.mk (by rw [card_insert_of_notMem hj,ct]) ct (subset_insert _ _) hi).old

theorem Hinge.support (h : Hinge a s v) : vertices (flap a s v) = insert v a := by
  rw [flap,vertices_add]
  simp only [vertices,singleton_biUnion,id_eq]
  have sub := h.inc
  ext x
  simp only [mem_union,mem_insert]
  grind

theorem Hinge.keeps (h : Hinge a s v) :
    KeepsBoundary (flap a s v) (splitAt {a} s v) := by
  refine ⟨?_,?_⟩
  · rw [h.support,split_vertices h.two.ge ⟨a,mem_singleton_self _,h.inc⟩]
    simp [vertices]
  intro e he r
  obtain ⟨b,hb,eb,uniq⟩ := r
  have sb : s ⊆ b := by
    rcases mem_insert.mp hb with rfl|eq
    · exact subset_insert _ _
    · rw [mem_singleton.mp eq];exact h.inc
  have miss : ¬ s ⊆ e := by
    intro sub
    have eq : s=e := eq_of_subset_of_card_le sub (by rw [h.two,he])
    subst e
    have same := (uniq _ mem_lip (subset_insert _ _)).trans (uniq _ mem_base h.inc).symm
    exact h.fresh (same ▸ mem_insert_self _ _)
  obtain ⟨i,hi,ie⟩ := not_subset.mp miss
  have area : e ⊆ insert v a := by
    rw [← h.support]
    exact eb.trans (in_vertices hb)
  have meets : (s \ e).card ≤ 1 := by
    have sub : s \ e ⊆ b \ e := sdiff_subset_sdiff sb (Subset.refl _)
    apply (card_le_card sub).trans
    rw [card_sdiff_of_subset eb,h.old.card b hb,he]
  refine ⟨_,split_makes (mem_singleton_self a) h.inc hi,?_,?_⟩
  · intro x hx
    apply mem_insert.mpr
    exact (mem_insert.mp (area hx)).imp_right fun k =>
      mem_erase.mpr ⟨fun q => ie (q ▸ hx),k⟩
  intro c hc sub
  obtain ⟨b',hb',k⟩ := mem_split.mp hc
  rw [mem_singleton.mp hb'] at k
  obtain ⟨_,j,hj,rfl⟩ := k.resolve_left (fun t => t.1 h.inc)
  have jv : j≠v := fun eq => h.fresh (eq ▸ h.inc hj)
  have je : j ∉ e := fun j' => (show j ∉ insert v (a.erase j) by simp [jv]) (sub j')
  rw [card_le_one.mp meets j (mem_sdiff.mpr ⟨hj,je⟩) i (mem_sdiff.mpr ⟨hi,ie⟩)]

theorem Hinge.grows (h : Hinge a s v) (g : Polygon D) (sub : flap a s v ⊆ D) :
    Grows (flap a s v) D :=
  g.root_pair (sub mem_base) (sub mem_lip) h.two h.inc (subset_insert _ _)

theorem Hinge.change (h : Hinge a s v) (g : Polygon D) (sub : flap a s v ⊆ D) :
    Polygon ((D \ flap a s v) ∪ splitAt {a} s v) ∧
    KeepsBoundary D ((D \ flap a s v) ∪ splitAt {a} s v) :=
  (h.grows g sub).rebuild g.mesh h.new h.keeps

theorem Hinge.context (h : Hinge a s v) (g : Polygon D) (sub : flap a s v ⊆ D)
    {b : Finset V} (hb : b ∈ D \ flap a s v) :
    (¬ s ⊆ b) ∧ (v ∈ b → ∀ j ∈ b, j ∈ a → j ∈ s) := by
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hb
  constructor
  · intro hit
    rcases g.mesh.edge _ h.two a (sub mem_base) _ (sub mem_lip) _ hd h.inc (subset_insert _ _) hit
        with e|e|e
    · exact h.fresh (e.symm ▸ mem_insert_self _ _)
    · exact hn (e ▸ mem_base)
    · exact hn (e ▸ mem_lip)
  · intro vb j jb ja
    have onB : ({v,j} : Finset V) ⊆ b := by exact insert_subset vb (singleton_subset_iff.mpr jb)
    have onV : ({v,j} : Finset V) ⊆ vertices (flap a s v) := by
      rw [h.support];exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem ja))
    obtain ⟨c,hc,both⟩ := (h.grows g sub).old_contact hd onB onV
    have k := both (mem_insert_self _ _)
    have kj : j ∈ c := both (by simp)
    rcases mem_insert.mp hc with rfl|he
    · exact (mem_insert.mp kj).resolve_left fun e => h.fresh (e ▸ ja)
    · exact (h.fresh (mem_singleton.mp he ▸ k)).elim

end Oct.Marked
