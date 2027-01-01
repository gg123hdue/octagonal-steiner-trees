import OctLatticeStar

/-!
Constructing all counterclockwise star lists by ear induction.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {i j v x : V}

def Stars (D : Complex V) (p : V → Plane) := ∀ x ∈ vertices D, ∃ l, Star D p x l

theorem first_stars {a : Finset V} (h : Regular {a} p) {k : V}
    (f : Left {a} p i j k) : Stars {a} p := by
  intro x hx
  obtain ⟨b,hb,hx⟩ := mem_vertices.mp hx
  rw [mem_singleton.mp hb,← mem_singleton.mp f.1] at hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨_,Star.triangle h f⟩
  · exact ⟨_,Star.triangle h f.rotate⟩
  · exact ⟨_,Star.triangle h f.rotate.rotate⟩

theorem add_leaf (h : Regular (insert {v,i,j} D) p) (fresh : v ∉ vertices D)
    (e : Exposed D p i j) (prev : Stars D p) : Stars (insert {v,i,j} D) p := by
  have old : Regular D p := h.sub (subset_insert _ _)
  have new : Regular {{v,i,j}} p := h.sub (singleton_subset_iff.mpr (mem_insert_self _ _))
  obtain ⟨k,hk⟩ := e.1
  have hi := (old.side hk).src
  have hj := (old.side hk).rev.src
  have f : Left {{v,i,j}} p v j i := by
    rcases new.choose_order (i:=i) (j:=j) (k:=v) (by rw [tri_rotate v i j]; simp) with a|b
    · have he := h.unique (a.extend (singleton_subset_iff.mpr (mem_insert_self _ _)))
        (hk.extend (subset_insert _ _))
      exact (fresh (he.symm ▸ (old.side hk.rotate.rotate).src)).elim
    · exact b.rotate.rotate
  intro x hx
  rw [← singleton_union]
  by_cases hxv : x=v
  · subst x
    exact ⟨_,(Star.triangle new f).keep fresh⟩
  by_cases hxi : x=i
  · subst x
    obtain ⟨l,sl⟩ := prev i hi
    obtain ⟨w,rfl⟩ := sl.head old e
    exact ⟨_,sl.prepend (Star.triangle new f.rotate.rotate) fresh⟩
  by_cases hxj : x=j
  · subst x
    obtain ⟨l,sl⟩ := prev j hj
    obtain ⟨w,rfl⟩ := sl.last old e
    exact ⟨_,sl.append_one (Star.triangle new f.rotate) fresh⟩
  have hn : x ∉ ({v,i,j} : Finset V) := by simp [hxv,hxi,hxj]
  obtain ⟨a,ha,hx⟩ := mem_vertices.mp hx
  have ho := (mem_insert.mp ha).resolve_left fun eq => hn (eq ▸ hx)
  obtain ⟨l,sl⟩ := prev x (mem_vertices.mpr ⟨a,ho,hx⟩)
  rw [union_comm]
  exact ⟨l,sl.keep (by simpa [vertices] using hn)⟩

/-- Every star can be read counterclockwise, including repeated planar
spokes. Each entry is an abstract neighbour and occurs exactly once. -/
theorem ordered_stars (d : Polygon D) (h : Regular D p) : Stars D p := by
  induction d with
  | @start a ha =>
    obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp ha
    rcases h.choose_order (mem_singleton_self _) with f|f <;> exact first_stars h f
  | @ear B a e v _ ha he sub edge fresh ih =>
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    have old := h.sub (subset_insert _ _)
    rcases old.select hij ⟨a,ha,sub,edge⟩ with f|f
    · exact add_leaf h fresh f (ih old)
    · rw [Finset.pair_comm i j] at h ⊢
      exact add_leaf h fresh f (ih old)

end
end Oct.Lattice
