import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Basic

/-!
A triangulated abstract polygon is built by gluing triangles on free boundary
edges, with exactly one fresh vertex per gluing. Copies (v,n) of a plane vertex
v need not agree. The input complex can have arbitrarily many triangles, but
there are at most two at each edge. No global numbering of sheets is assumed.
-/
set_option autoImplicit false
namespace Oct.Marked

abbrev Copy (V : Type*) := V × ℕ
abbrev Complex (V : Type*) := Finset (Finset V)

variable {V : Type*} [DecidableEq V]

def source (a : Finset (Copy V)) : Finset V := a.image Prod.fst
def vertices (D : Complex V) : Finset V := D.biUnion id

theorem source_mono {a b : Finset (Copy V)} (h : a ⊆ b) : source a ⊆ source b :=
  Finset.image_subset_image h

theorem mem_vertices {D : Complex V} {v : V} :
    v ∈ vertices D ↔ ∃ a ∈ D, v ∈ a := by simp [vertices]

/-- Each step glues one triangle with a new vertex to a boundary edge.
No gluing along two different edges is allowed. -/
inductive Polygon : Complex V → Prop
  | start {a : Finset V} (ha : a.card = 3) : Polygon {a}
  | ear {D : Complex V} {a e : Finset V} {v : V}
      (smaller : Polygon D) (ha : a ∈ D) (he : e.card = 2) (sub : e ⊆ a)
      (boundary : ∀ t ∈ D, e ⊆ t → t = a) (fresh : v ∉ vertices D) :
      Polygon (insert (insert v e) D)

/-- The only incidence hypotheses on the input used to unfold it. -/
structure TriMesh (T : Complex V) : Prop where
  size : ∀ t ∈ T, t.card = 3
  edge : ∀ e : Finset V, e.card = 2 → ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
    e ⊆ a → e ⊆ b → e ⊆ c → a = b ∨ a = c ∨ b = c

/-- Local injectivity over the stars of edges, not over the whole mesh. -/
structure Sheet (T : Complex V) (D : Complex (Copy V)) : Prop where
  polygon : Polygon D
  faces : ∀ a ∈ D, source a ∈ T
  faithful : ∀ a ∈ D, ∀ b ∈ D, ∀ e : Finset (Copy V), e.card = 2 →
     e ⊆ a → e ⊆ b → source a = source b → a = b

theorem Polygon.card {D : Complex V} (d : Polygon D) : ∀ a ∈ D, a.card = 3 := by
  induction d with
  | start ha =>
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact ha
  | @ear D a e v _ ha he sub _ fresh ih =>
    intro b hb
    rcases Finset.mem_insert.mp hb with h|h
    · have hv : v ∉ e := fun hh => fresh (mem_vertices.mpr ⟨a,ha,sub hh⟩)
      rw [h, Finset.card_insert_of_notMem hv,he]
    · exact ih b h

variable {T : Complex V} {D : Complex (Copy V)} {a : Finset (Copy V)}

theorem Sheet.inj (g : TriMesh T) (d : Sheet T D) (h : a ∈ D) :
    Set.InjOn Prod.fst (a : Set (Copy V)) := by
  apply Finset.card_image_iff.mp
  exact (g.size _ (d.faces a h)).trans (d.polygon.card a h).symm

theorem Sheet.card_subset (g : TriMesh T) (d : Sheet T D) (h : a ∈ D)
    {e : Finset (Copy V)} (he : e ⊆ a) : (source e).card = e.card :=
  Finset.card_image_of_injOn (d.inj g h |>.mono he)

theorem fresh_copy (D : Complex (Copy V)) (v : V) : ∃ n, (v,n) ∉ vertices D := by
  refine ⟨(vertices D).sup Prod.snd + 1, ?_⟩
  intro h
  have hle := Finset.le_sup (f := Prod.snd) h
  exact Nat.not_succ_le_self _ hle

theorem TriMesh.start (g : TriMesh T) {t : Finset V} (h : t ∈ T) :
    ∃ A : Finset (Copy V), Sheet T {A} ∧ source A = t := by
  let f : V → Copy V := fun v => (v,0)
  let A := t.image f
  have hf : Function.Injective f := by
    intro v w q
    exact congrArg Prod.fst q
  have ha : A.card = 3 := (Finset.card_image_of_injective _ hf).trans (g.size t h)
  have hs : source A = t := by simp [source,A,f,Finset.image_image,Function.comp_def]
  refine ⟨A,⟨.start ha,?_,?_⟩,hs⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb,hs]
    exact h
  · intro b hb c hc _ _ _ _ _
    exact (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hc).symm

/-- A new sheet may always be reached across the specified abstract edge.
We either reuse the existing opposite face or prove the edge is free and
add exactly one fresh copy of the missing third vertex. -/
theorem Sheet.cross (d : Sheet T D) (g : TriMesh T) (ha : a ∈ D)
    {e : Finset (Copy V)} (he : e ⊆ a) (two : e.card = 2)
    {b : Finset V} (hb : b ∈ T) (meet : source e ⊆ b) :
    ∃ D' : Complex (Copy V), D ⊆ D' ∧ Sheet T D' ∧
      ∃ a' ∈ D', source a' = b ∧ e ⊆ a' := by
  by_cases old : ∃ z ∈ D, source z = b ∧ e ⊆ z
  · exact ⟨D,Finset.Subset.refl _,d,old⟩
  have ec : (source e).card = 2 := (d.card_subset g ha he).trans two
  have boundary : ∀ u ∈ D, e ⊆ u → u = a := by
    intro u hu eu
    have m := g.edge (source e) ec (source u) (d.faces _ hu) (source a)
      (d.faces _ ha) b hb (source_mono eu) (source_mono he) meet
    rcases m with q|q|q
    · exact d.faithful _ hu _ ha e two eu he q
    · exact (old ⟨u,hu,q,eu⟩).elim
    · exact (old ⟨a,ha,q,he⟩).elim
  have clt : (source e).card < b.card := by rw [ec,g.size b hb];decide
  obtain ⟨v,hv,nv⟩ := Finset.exists_mem_notMem_of_card_lt_card clt
  obtain ⟨n,fresh⟩ := fresh_copy D v
  let t := insert (v,n) e
  have st : source t = b := by
    have eq : source t = insert v (source e) := by simp [source,t]
    rw [eq]
    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset hv meet)
      (by rw [Finset.card_insert_of_notMem nv,ec,g.size b hb])
  have nodup : ∀ z ∈ D, ∀ u : Finset (Copy V), u.card = 2 →
      u ⊆ t → u ⊆ z → source t ≠ source z := by
    intro z hz u htwo ut uz h
    have ue : u ⊆ e := by
      intro w hw
      rcases Finset.mem_insert.mp (ut hw) with hw'|hw'
      · have vw := uz hw
        rw [hw'] at vw
        exact (fresh (mem_vertices.mpr ⟨z,hz,vw⟩)).elim
      · exact hw'
    have us := Finset.eq_of_subset_of_card_le ue (by rw [two,htwo])
    exact old ⟨z,hz,h.symm.trans st,us ▸ uz⟩
  refine ⟨insert t D,Finset.subset_insert _ _,
    ⟨.ear d.polygon ha two he boundary fresh,?_,?_⟩,
    t,Finset.mem_insert_self _ _,st,Finset.subset_insert _ _⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · rw [h,st]
      exact hb
    · exact d.faces _ h
  · intro x hx y hy u hu ux uy eq
    rcases Finset.mem_insert.mp hx with h|h <;> rcases Finset.mem_insert.mp hy with k|k
    · exact h.trans k.symm
    · subst x
      exact (nodup _ k u hu ux uy eq).elim
    · subst y
      exact (nodup _ h u hu uy ux eq.symm).elim
    · exact d.faithful _ h _ k u hu ux uy eq

/-- At a nonvertex point at least two supporting vertices are needed.
With three, the current face is forced. With two, the result above applies. -/
theorem Sheet.follow (d : Sheet T D) (g : TriMesh T) (ha : a ∈ D)
    {e : Finset (Copy V)} (he : e ⊆ a) (two : 2 ≤ (source e).card)
    {b : Finset V} (hb : b ∈ T) (meet : source e ⊆ b) :
    ∃ D' : Complex (Copy V), D ⊆ D' ∧ Sheet T D' ∧
      ∃ a' ∈ D', source a' = b ∧ e ⊆ a' := by
  rcases two.eq_or_lt with h | h
  · exact d.cross g ha he ((d.card_subset g ha he).symm.trans h.symm) hb meet
  · have u : source e = source a :=
      Finset.eq_of_subset_of_card_le (source_mono he) (by rw [g.size _ (d.faces a ha)];omega)
    have v : source e = b := Finset.eq_of_subset_of_card_le meet (by rw [g.size _ hb];omega)
    exact ⟨D,Finset.Subset.refl _,d,a,ha,u.symm.trans v,he⟩

/-- Pull a source support back within a chosen triangle. -/
theorem copy_support {t : Finset V} (sub : t ⊆ source a) :
    ∃ e : Finset (Copy V), e ⊆ a ∧ source e = t := by
  refine ⟨a.filter fun v => v.1 ∈ t, Finset.filter_subset _ _, ?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hw).2
  · intro hv
    obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp (sub hv)
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hw' ▸ hv⟩,hw'⟩

end Oct.Marked
