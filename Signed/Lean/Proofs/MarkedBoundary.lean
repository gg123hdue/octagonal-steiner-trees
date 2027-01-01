import MarkedRoot
/-!
A replacement of a subpolygon with exactly the same vertices and the same
outer edges remains a polygon in its original context. We need only the
forward implication on the outer edges.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D B C : Complex V} {a e s : Finset V} {v : V}

def Rim (D : Complex V) (s : Finset V) : Prop :=
  ∃ a ∈ D, s ⊆ a ∧ ∀ b ∈ D, s ⊆ b → b=a

structure KeepsBoundary (B C : Complex V) : Prop where
  same : vertices B = vertices C
  keep : ∀ s : Finset V, s.card=2 → Rim B s → Rim C s

theorem Rim.add (menu : Rim D e) (he : e.card=2) (fresh : v ∉ vertices D)
    (hs : s.card=2) :
    Rim (insert (insert v e) D) s ↔
      (v ∈ s ∧ s ⊆ insert v e) ∨ (s ≠ e ∧ Rim D s) := by
  obtain ⟨a,ha,inc,_⟩ := menu
  have old {b : Finset V} (hb : b ∈ D) (sb : s ⊆ b) : v ∉ s :=
    fun hv => fresh (mem_vertices.mpr ⟨b,hb,sb hv⟩)
  have new (k : s ⊆ insert v e) (hv : v ∉ s) : s=e := by
    apply eq_of_subset_of_card_le _ (by omega)
    intro i hi
    exact (mem_insert.mp (k hi)).resolve_left fun eq => hv (eq ▸ hi)
  constructor
  · rintro ⟨b,hb,sb,uniq⟩
    rcases mem_insert.mp hb with rfl|hb'
    · left
      refine ⟨?_,sb⟩
      by_contra hv
      have eq := uniq a (mem_insert_of_mem ha) ((new sb hv).symm ▸ inc)
      exact new_face fresh e (eq ▸ ha)
    · right
      have ne : s≠e := by
        rintro rfl
        have eq := uniq _ (mem_insert_self _ _) (subset_insert _ _)
        exact new_face fresh s (eq.symm ▸ hb')
      exact ⟨ne,b,hb',sb,fun _ h k => uniq _ (mem_insert_of_mem h) k⟩
  · rintro (⟨hv,sub⟩|⟨ne,b,hb,sb,uniq⟩)
    · refine ⟨_,mem_insert_self _ _,sub,?_⟩
      intro t ht st
      exact (mem_insert.mp ht).resolve_right (fun h => old h st hv)
    · refine ⟨b,mem_insert_of_mem hb,sb,?_⟩
      intro t ht st
      exact uniq _ ((mem_insert.mp ht).resolve_left fun eq => ne
        (new (eq ▸ st) (old hb sb))) st

theorem KeepsBoundary.attach (k : KeepsBoundary B C) (r : Rim B e) (he : e.card=2)
    (fresh : v ∉ vertices B) :
    KeepsBoundary (insert (insert v e) B) (insert (insert v e) C) := by
  have fresh' : v ∉ vertices C := k.same ▸ fresh
  refine ⟨by rw [vertices_add,vertices_add,k.same],?_⟩
  intro s hs g
  rw [Rim.add (k.keep e he r) he fresh' hs]
  exact ((r.add he fresh hs).mp g).imp_right fun h => ⟨h.1,k.keep _ hs h.2⟩

omit [DecidableEq V] in
theorem TriMesh.subset (g : TriMesh D) (k : B ⊆ D) : TriMesh B :=
  ⟨fun _ h => g.size _ (k h),fun e he a ha b hb c hc =>
    g.edge e he a (k ha) b (k hb) c (k hc)⟩

theorem TriMesh.was_rim (g : TriMesh (insert (insert v e) D))
    (ha : a ∈ D) (he : e.card=2) (inc : e ⊆ a) (f : v ∉ vertices D) : Rim D e := by
  refine ⟨a,ha,inc,?_⟩
  intro b hb eb
  rcases g.edge _ he b (mem_insert_of_mem hb) a (mem_insert_of_mem ha)
    _ (mem_insert_self _ _) eb inc (subset_insert _ _) with q|q|q
  · exact q
  · exact (new_face f _ (q ▸ hb)).elim
  · exact (new_face f _ (q ▸ ha)).elim

theorem Grows.rebuild (g : Grows B D) (mesh : TriMesh D)
    (out : Polygon C) (k : KeepsBoundary B C) :
    Polygon ((D \ B) ∪ C) ∧ KeepsBoundary D ((D \ B) ∪ C) := by
  induction g with
  | same => simpa using (And.intro out k)
  | @more D a e w prev ha he inc hw ih =>
    obtain ⟨d,pres⟩ := ih (mesh.subset (subset_insert _ _))
    have r := mesh.was_rim ha he inc hw
    obtain ⟨b,hb,s,uniq⟩ := pres.keep _ he r
    have ne : insert w e ∉ B := fun h => new_face hw _ (prev.incl h)
    have eq : (insert (insert w e) D \ B) ∪ C = insert (insert w e) ((D \ B) ∪ C) := by
      ext i
      simp only [mem_union,mem_sdiff,mem_insert]
      grind
    rw [eq]
    exact ⟨.ear d hb he s uniq (pres.same ▸ hw),pres.attach r he hw⟩

end Oct.Marked
