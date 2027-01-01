import MarkedValidity
import MarkedBoundary
/-! Relabelling by any function injective on the actual vertex set. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
    {D : Complex V} {a b s : Finset V} {f : V → W}
    {p : V → Plane} {p' : W → Plane}

def relabel (D : Complex V) (f : V → W) : Complex W :=
  D.image fun a => a.image f

theorem vertices_relabel (D : Complex V) (f : V → W) :
    vertices (relabel D f) = (vertices D).image f := by
  ext w
  constructor
  · intro h
    obtain ⟨a,ha,hw⟩ := mem_vertices.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact mem_image_of_mem _ (in_vertices hb hv)
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,hx⟩ := mem_vertices.mp hi
    exact mem_vertices.mpr ⟨a.image f,mem_image_of_mem _ ha,mem_image_of_mem _ hx⟩

theorem recover_subset (h : Set.InjOn f (↑(vertices D)))
    (ha : a ⊆ vertices D) (hb : b ⊆ vertices D)
    (hs : a.image f ⊆ b.image f) : a ⊆ b := by
  intro i hi
  obtain ⟨j,hj,hji⟩ := mem_image.mp (hs (mem_image_of_mem _ hi))
  exact (h (hb hj) (ha hi) hji) ▸ hj

theorem recover_face (h : Set.InjOn f (↑(vertices D))) (ha : a ∈ D) (hb : b ∈ D)
    (e : a.image f = b.image f) : a=b :=
  Finset.Subset.antisymm (recover_subset h (in_vertices ha) (in_vertices hb) e.subset)
    (recover_subset h (in_vertices hb) (in_vertices ha) e.symm.subset)

theorem Rim.relabel (r : Rim D s) (f : V → W) (h : Set.InjOn f (↑(vertices D))) :
    Rim (Marked.relabel D f) (s.image f) := by
  obtain ⟨a,ha,hsa,huniq⟩ := r
  refine ⟨a.image f,mem_image_of_mem _ ha,image_mono f hsa,?_⟩
  intro c hc sub
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  have sub' := recover_subset h (hsa.trans (in_vertices ha)) (in_vertices hb) sub
  rw [huniq b hb sub']

theorem Polygon.relabel (g : Polygon D) (f : V → W) (h : Set.InjOn f (↑(vertices D))) :
    Polygon (Marked.relabel D f) := by
  induction g with
  | @start a ha =>
    have hi : a ⊆ vertices {a} := in_vertices (mem_singleton_self _)
    rw [Marked.relabel,image_singleton]
    exact .start ((card_image_iff.mpr (h.mono hi)).trans ha)
  | @ear D a e v old ha he sub bound fresh ih =>
    have hold : vertices D ⊆ vertices (insert (insert v e) D) := by
      intro i hi
      obtain ⟨b,hb,hi⟩ := mem_vertices.mp hi
      exact mem_vertices.mpr ⟨b,mem_insert_of_mem hb,hi⟩
    have h' := h.mono (show (↑(vertices D) : Set V) ⊆ _ from hold)
    have hv : v ∈ vertices (insert (insert v e) D) :=
      mem_vertices.mpr ⟨_,mem_insert_self _ _,mem_insert_self _ _⟩
    have hm : Rim D e := ⟨a,ha,sub,bound⟩
    obtain ⟨c,hc,hsc,huniq⟩ := hm.relabel f h'
    simp only [Marked.relabel,image_insert]
    refine .ear (ih h') hc ?_ hsc huniq ?_
    · have hh : e ⊆ vertices D := sub.trans (in_vertices ha)
      exact (card_image_iff.mpr (h'.mono hh)).trans he
    · change f v ∉ vertices (Marked.relabel D f)
      rw [vertices_relabel]
      intro he'
      obtain ⟨w,hw,hwe⟩ := mem_image.mp he'
      exact fresh ((h (hold hw) hv hwe) ▸ hw)


def mapPair (f : V → W) (i : V × V) := (f i.1,f i.2)

def relabelO (D : Complex V) (f : V → W) (O : Finset V → Finset (V × V))
    (B : Finset W) : Finset (W × W) :=
  ((D.filter (fun a => a.image f = B)).biUnion O).image (mapPair f)

variable {O : Finset V → Finset (V × V)}

theorem relabelO_apply (h : Set.InjOn f (↑(vertices D))) (ha : a ∈ D) :
    relabelO D f O (a.image f) = (O a).image (mapPair f) := by
  have he : D.filter (fun t => t.image f = a.image f) = {a} := by
    ext t
    simp only [mem_filter,mem_singleton]
    exact ⟨fun q => recover_face h q.1 ha q.2,by rintro rfl; exact ⟨ha,rfl⟩⟩
  simp [relabelO,he]

omit [DecidableEq W] in
theorem Cycle.endpoints {L : Finset (V × V)} (c : Cycle p a L)
    (e : V × V) (he : e ∈ L) : e.1 ∈ a ∧ e.2 ∈ a := by
  obtain ⟨i,j,k,rfl,rfl,_⟩ := c
  simp only [arrows, mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl <;> simp

theorem Orientation.relabel (q : Orientation D p O) (f : V → W)
    (h : Set.InjOn f (↑(vertices D))) (hp : ∀ i ∈ vertices D, p' (f i)=p i) :
    Orientation (Marked.relabel D f) p' (relabelO D f O) where
  order := by
    intro B hB
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hB
    rw [relabelO_apply h ha]
    obtain ⟨i,j,k,rfl,he,ht⟩ := q.order a ha
    refine ⟨f i,f j,f k,?_,?_,?_⟩
    · simp
    · simp [he, arrows, mapPair]
    · rwa [hp i (in_vertices ha (by simp)),hp j (in_vertices ha (by simp)),
        hp k (in_vertices ha (by simp))]
  separate := by
    intro A hA B hB hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    rw [relabelO_apply h ha,relabelO_apply h hb]
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,he⟩ := mem_image.mp hj
    obtain ⟨ui,uj⟩ := (q.order _ ha).endpoints _ hu
    obtain ⟨vi,vj⟩ := (q.order _ hb).endpoints _ hv
    have eq : v = u := Prod.ext
      (h (in_vertices hb vi) (in_vertices ha ui) (congrArg Prod.fst he))
      (h (in_vertices hb vj) (in_vertices ha uj) (congrArg Prod.snd he))
    have ne : a ≠ b := by rintro rfl; exact hn rfl
    exact disjoint_left.mp (q.separate a ha b hb ne) hu (eq ▸ hv)

theorem Valid.relabel (q : Valid D p) (f : V → W)
    (h : Set.InjOn f (↑(vertices D))) (hp : ∀ i ∈ vertices D, p' (f i)=p i) :
    Valid (Marked.relabel D f) p' := by
  obtain ⟨O,u⟩ := q
  exact ⟨_,u.relabel f h hp⟩

end Oct.Marked
