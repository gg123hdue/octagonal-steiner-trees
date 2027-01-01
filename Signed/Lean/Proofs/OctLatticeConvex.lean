import OctLatticeFluxRim

/-!
Every side of every ear subpolygon supports all remaining labels.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

namespace Flux

theorem insert_between {i j z k : ℕ} (h : Around i z j) (g : Around i j k) :
    Around i z k ∧ Around z j k := by
  unfold Around at *
  omega

theorem insert_outside {x y i j z : ℕ}
    (h : Around i z j) (a : x=i ∨ x=j ∨ Around i j x)
    (b : y=i ∨ y=j ∨ Around i j y)
    (c : i=x ∨ i=y ∨ Around x y i)
    (d : j=x ∨ j=y ∨ Around x y j)
    (ne : x ≠ i ∨ y ≠ j) (f : x ≠ y) : Around x y z := by
  unfold Around at *
  omega

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {n : V → ℕ} {i j k v : V}

def Ordered (D : Complex V) (p : V → Plane) (n : V → ℕ) : Prop :=
  ∀ ⦃i j k : V⦄, Left D p i j k → Around (n i) (n j) (n k)
def ConvexRim (D : Complex V) (p : V → Plane) (n : V → ℕ) : Prop :=
  ∀ ⦃i j : V⦄, Exposed D p i j → ∀ k ∈ vertices D, i=k ∨ j=k ∨ Around (n i) (n j) (n k)

theorem exposed_rank (h : Exposed D p i j) (o : Ordered D p n) : n i ≠ n j := by
  obtain ⟨k,g⟩ := h.1
  have := o g
  unfold Around at this
  omega

theorem rim_one {a : Finset V} (o : Ordered {a} p n) : ConvexRim {a} p n := by
  intro i j h x hx
  obtain ⟨k,f⟩ := h.1
  obtain ⟨b,hb,m⟩ := mem_vertices.mp hx
  rw [mem_singleton.mp hb,← mem_singleton.mp f.1] at m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (o f))

theorem first_triangle (reg : Regular (insert {v,i,j} D) p) (fresh : v ∉ vertices D)
    (old : Exposed D p i j) : Left (insert {v,i,j} D) p v j i := by
  obtain ⟨k,hk⟩ := old.1
  rcases reg.choose_order (i:=i) (j:=j) (k:=v) (by rw [tri_rotate v i j]; simp) with a|b
  · have he := reg.unique a (hk.extend (subset_insert _ _))
    exact (fresh (he.symm ▸ ((reg.sub (subset_insert _ _)).side hk.rotate.rotate).src)).elim
  exact b.rotate.rotate

theorem vertex_cases (reg : Regular D p) (old : Exposed D p i j)
    (hx : k ∈ vertices (insert {v,i,j} D)) : k=v ∨ k ∈ vertices D := by
  obtain ⟨r,h⟩ := old.1
  have u := reg.side h
  rw [vertices_add,insert_union,union_eq_right.mpr (by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact u.src
    exact u.rev.src)] at hx
  exact mem_insert.mp hx

def Distinct (D : Complex V) (n : V → ℕ) : Prop :=
  ∀ i ∈ vertices D, ∀ j ∈ vertices D, n i = n j → i = j

theorem ranked (h : ConvexRim D p n) (e : Exposed D p i j) (m : k ∈ vertices D) :
    n k = n i ∨ n k = n j ∨ Around (n i) (n j) (n k) := by
  rcases h e k m with rfl|rfl|g
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr g)

theorem rim_new (reg : Regular (insert {v,i,j} D) p)
    (fresh : v ∉ vertices D) (old : Exposed D p i j)
    (dst : Distinct D n) (o : Ordered (insert {v,i,j} D) p n)
    (prev : ConvexRim D p n) :
    ConvexRim (insert {v,i,j} D) p n := by
  have B := reg.sub (subset_insert _ _ : D ⊆ insert {v,i,j} D)
  have u := first_triangle reg fresh old
  have add := o u.rotate.rotate
  have o' : Ordered D p n := fun _ _ _ f => o (f.extend (subset_insert _ _))
  obtain ⟨r,hr⟩ := old.1
  have hi := (B.side hr).src
  have hj := (B.side hr).rev.src
  intro x y e w hw
  obtain ⟨z,f⟩ := e.1
  rcases mem_insert.mp f.1 with eq|h
  · have eq' : ({v,j,i} : Finset V) = {x,y,z} := by
      rw [eq,Finset.pair_comm j i]
    rcases Left.cyclic reg u f eq' with g|g|g
    · rw [g.1,g.2.1]
      rcases vertex_cases B old hw with rfl|m
      · exact .inl rfl
      rcases prev old w m with rfl|rfl|t
      · exact .inr (.inr (o u))
      · exact .inr (.inl rfl)
      exact .inr (.inr (insert_between add t).2)
    · have q := e.2
      rw [g.1,g.2.1] at q
      exact (q ⟨_,hr.extend (subset_insert _ _)⟩).elim
    · rw [g.1,g.2.1]
      rcases vertex_cases B old hw with rfl|m
      · exact .inr (.inl rfl)
      rcases prev old w m with rfl|rfl|t
      · exact .inl rfl
      · exact .inr (.inr add)
      exact .inr (.inr (insert_between add t).1)

  have sub : Exposed D p x y := by
    refine ⟨⟨z,h,f.2⟩,?_⟩
    rintro ⟨w,g⟩
    exact e.2 ⟨_,g.extend (subset_insert _ _)⟩
  rcases vertex_cases B old hw with rfl|m
  · have side := B.side (show Left D p x y z from ⟨h,f.2⟩)
    refine .inr (.inr (insert_outside add (ranked prev old side.src)
      (ranked prev old side.rev.src) (ranked prev sub hi) (ranked prev sub hj)
      ?_ (exposed_rank sub o')))
    by_contra! bad
    have eqx := dst x side.src i hi bad.1
    have eqy := dst y side.rev.src j hj bad.2
    have q := e.2
    rw [eqx,eqy] at q
    exact q ⟨_,u.rotate⟩
  exact prev sub w m

theorem convex (d : Polygon D) (reg : Regular D p)
    (dst : Distinct D n) (o : Ordered D p n) : ConvexRim D p n := by
  induction d with
  | start => exact rim_one o
  | @ear B a e v _ ha he sub edge fresh ih =>
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    have old := reg.sub (subset_insert _ _ : B ⊆ insert {v,i,j} B)
    have lift (k : V) (hk : k ∈ vertices B) : k ∈ vertices (insert {v,i,j} B) := by
      obtain ⟨f,hf,g⟩ := mem_vertices.mp hk
      exact mem_vertices.mpr ⟨f,mem_insert_of_mem hf,g⟩
    have d' : Distinct B n := fun x hx y hy => dst x (lift _ hx) y (lift _ hy)
    have prev := ih old d' (fun _ _ _ h => o (h.extend (subset_insert _ _)))
    rcases old.select hij ⟨a,ha,sub,edge⟩ with h|h
    · exact rim_new reg fresh h d' o prev
    rw [Finset.pair_comm i j] at reg o ⊢
    exact rim_new reg fresh h d' o prev

end Flux

end
end Oct.Lattice
