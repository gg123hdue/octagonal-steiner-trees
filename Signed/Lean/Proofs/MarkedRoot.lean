import MarkedPolygon

/-!
Reroot a polygon at any triangle or any pair of adjacent triangles.
During a reordering retain the old-edge and fresh-vertex conditions.
The boundary condition can then be reconstructed from the global
at-most-two incidence bound.
-/
set_option autoImplicit false
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D B C : Complex V} {a b e : Finset V} {v : V}

theorem vertex_mono (sub : B ⊆ D) : vertices B ⊆ vertices D := by
  intro i hi
  obtain ⟨s,hs,k⟩ := mem_vertices.mp hi
  exact mem_vertices.mpr ⟨_,sub hs,k⟩

theorem vertices_add (D : Complex V) (a : Finset V) :
    vertices (insert a D) = a ∪ vertices D := by simp [vertices]

theorem new_face (fresh : v ∉ vertices D) (e : Finset V) : insert v e ∉ D :=
  fun k => fresh (mem_vertices.mpr ⟨_,k,mem_insert_self _ _⟩)

theorem Polygon.mesh (g : Polygon D) : TriMesh D := by
  refine ⟨g.card,?_⟩
  induction g with
  | start =>
    intro _ _ a ha b hb _ _ _ _ _
    exact Or.inl ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
  | @ear D a e v _ ha he sub bd fresh ih =>
    intro s hs t ht u hu w hw st su sw
    have old {x : Finset V} (hx : x ∈ D) (hit : s ⊆ x) (k : s ⊆ insert v e) : x=a := by
      have hsub : s ⊆ e := by
        intro i hi
        exact (mem_insert.mp (k hi)).resolve_left fun eq =>
          fresh (mem_vertices.mpr ⟨_,hx,eq ▸ hit hi⟩)
      have h : s=e := eq_of_subset_of_card_le hsub (by omega)
      exact bd _ hx (h ▸ hit)
    rcases mem_insert.mp ht with rfl|ht <;>
      rcases mem_insert.mp hu with rfl|hu <;>
      rcases mem_insert.mp hw with rfl|hw
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ((old hu su st).trans (old hw sw st).symm))
    · exact .inr (.inr rfl)
    · exact .inr (.inl ((old ht st su).trans (old hw sw su).symm))
    · exact .inl ((old ht st sw).trans (old hu su sw).symm)
    · exact ih _ hs _ ht _ hu _ hw st su sw

inductive Grows (B : Complex V) : Complex V → Prop
  | same : Grows B B
  | more {D : Complex V} {a e : Finset V} {v : V} (prev : Grows B D)
      (ha : a ∈ D) (he : e.card = 2) (sub : e ⊆ a) (fresh : v ∉ vertices D) :
      Grows B (insert (insert v e) D)

theorem Grows.incl (g : Grows B D) : B ⊆ D := by
  induction g with
  | same => exact Subset.refl _
  | more _ _ _ _ _ ih => exact ih.trans (subset_insert _ _)

theorem Grows.thenGrow (g : Grows B C) (h : Grows C D) : Grows B D := by
  induction h with
  | same => exact g
  | more _ ha he s f ih => exact .more ih ha he s f

/-- A new seed face may be moved before any sequence of attachments whose
new vertices it avoids. -/
theorem Grows.carry (g : Grows B D) (fresh : v ∉ vertices D)
    (sub : b ⊆ insert v (vertices B)) : Grows (insert b B) (insert b D) := by
  induction g with
  | same => exact .same
  | @more D a e w prev ha he inc hw ih =>
    have fv : v ∉ vertices D := fun k => fresh (vertex_mono (subset_insert _ _) k)
    have fw : w ∉ vertices (insert b D) := by
      rw [vertices_add]
      intro hit
      have wb := (mem_union.mp hit).resolve_right hw
      rcases mem_insert.mp (sub wb) with eq|h
      · subst w
        exact fresh (mem_vertices.mpr ⟨_,mem_insert_self _ _,mem_insert_self _ _⟩)
      · exact hw (vertex_mono prev.incl h)
    rw [insert_comm b]
    exact .more (ih fv) (mem_insert_of_mem ha) he inc fw

theorem Polygon.root_at (g : Polygon D) (hb : b ∈ D) : Grows {b} D := by
  induction g generalizing b with
  | start => rw [mem_singleton.mp hb];exact .same
  | @ear D a e v prev ha he sub _ fresh ih =>
    rcases mem_insert.mp hb with rfl|hb
    · obtain ⟨u,hu,eq⟩ := exists_eq_insert_iff.mpr
        (show e ⊆ a ∧ e.card+1=a.card from ⟨sub,by rw [he,prev.card _ ha]⟩)
      have ne : u≠v := by
        intro en
        exact fresh (mem_vertices.mpr ⟨a,ha,by rw [← eq,← en];exact mem_insert_self _ _⟩)
      have f : u ∉ vertices ({insert v e} : Complex V) := by simp [vertices,ne,hu]
      have seed : Grows {insert v e} (insert a {insert v e}) := by
        rw [← eq]
        exact .more .same (mem_singleton_self _) he (subset_insert _ _) f
      have k : insert v e ⊆ insert v (vertices ({a} : Complex V)) :=
        insert_subset_insert _ (by simpa [vertices] using sub)
      have later := (ih ha).carry fresh k
      rw [pair_comm] at later
      exact seed.thenGrow later
    · exact .more (ih hb) ha he sub fresh

theorem Grows.first (g : Grows B D) (ha : a ∈ B) (he : e.card = 2) (sub : e ⊆ a)
    (hb : b ∈ D) (edge : e ⊆ b) : Grows (insert b B) D := by
  induction g with
  | same => rw [insert_eq_of_mem hb]; exact .same
  | @more D c t w prev hc ht inc hw ih =>
    rcases mem_insert.mp hb with eq|hb
    · subst b
      have et : e ⊆ t := by
        intro i hi
        exact (mem_insert.mp (edge hi)).resolve_left fun eq =>
          hw (mem_vertices.mpr ⟨_,prev.incl ha,eq ▸ sub hi⟩)
      have eq : e=t := eq_of_subset_of_card_le et (by omega)
      subst t
      exact prev.carry hw (insert_subset_insert _
        (fun _ hi => mem_vertices.mpr ⟨_,ha,sub hi⟩))
    · exact .more (ih hb) hc ht inc hw

theorem Polygon.root_pair (g : Polygon D) (ha : a ∈ D) (hb : b ∈ D)
    (he : e.card = 2) (ea : e ⊆ a) (eb : e ⊆ b) : Grows {b,a} D :=
  (g.root_at ha).first (mem_singleton_self _) he ea hb eb

theorem Grows.old_contact (g : Grows B D) (hb : b ∈ D) (sub : e ⊆ b)
    (old : e ⊆ vertices B) : ∃ a ∈ B, e ⊆ a := by
  induction g generalizing b with
  | same => exact ⟨b,hb,sub⟩
  | @more D a t w prev ha _ inc hw ih =>
    rcases mem_insert.mp hb with eq|hb
    · subst b
      apply ih ha
      intro i hi
      exact inc ((mem_insert.mp (sub hi)).resolve_left (fun eq =>
        hw (vertex_mono prev.incl (eq ▸ old hi))))
    · exact ih hb sub

end Oct.Marked
