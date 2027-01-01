import MarkedSegment

/-!
A finite straight tree represented in a parent-before-child order.
The input tree has no face itinerary. We establish one for every edge and
carry along any already chosen vertex, including at non-transverse contacts.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {V : Type*} [DecidableEq V] {T : Complex V} {p : V → Plane}
variable {P : List Plane} {K : List (Plane × Plane)}

/-- Every finite straight tree can be specified by a root and successive
edges from old to new vertices. Coinciding vertices are allowed here. -/
inductive PlaneTree : List Plane → List (Plane × Plane) → Prop
  | root (x : Plane) : PlaneTree [x] []
  | grow {P : List Plane} {K : List (Plane × Plane)} {x : Plane}
      (prev : PlaneTree P K) (atx : x ∈ P) (y : Plane) :
      PlaneTree (y :: P) ((x,y) :: K)

/-- All sites and segments are in the source triangulation. A parent
and the open part of a segment must miss every source vertex. -/
structure Located (T : Complex V) (p : V → Plane)
    (P : List Plane) (K : List (Plane × Plane)) : Prop where
  sites : ∀ x ∈ P, x ∈ region T p
  segments : ∀ e ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, line e.1 e.2 t ∈ region T p
  clear : ∀ e ∈ K, ∀ t ∈ Set.Ico (0:ℝ) 1,
       ∀ v ∈ vertices T, line e.1 e.2 t ≠ p v

def Subdivision (T : Complex V) (p : V → Plane) (P : List Plane) (c : ℝ) :=
  ∃ xs H, Trace T xs H ∧ weight dist H = c ∧
    (∀ z ∈ xs, Represents p z.1 z.2) ∧
    (∀ x ∈ P, address T p x ∈ xs)

theorem extend_edge (g : Embedded T p) {x y : Plane} {c : ℝ}
    (prev : Subdivision T p P c) (atx : x ∈ P)
    (cover : ∀ t ∈ Set.Icc (0:ℝ) 1, line x y t ∈ region T p)
    (avoid : ∀ t ∈ Set.Ico (0:ℝ) 1, ∀ v ∈ vertices T, line x y t ≠ p v) :
    Subdivision T p (y::P) (dist x y+c) := by
  let C : Face T → Set ℝ := fun i => line x y ⁻¹' (hull p i.val)
  have hc : ∀ i, IsClosed (C i) :=
    fun i => (closed_hull _ _).preimage (continuous_line x y)
  have cv : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ j, t ∈ C j := by
    intro t ht
    obtain ⟨a,ha,h⟩ := region_cover (cover t ht)
    exact ⟨⟨a,ha⟩,h⟩
  let Q := fun t : ℝ => Subdivision T p (line x y t :: P) (dist x (line x y t)+c)
  have h0 : Q 0 := by
    simp only [Q,line_zero,dist_self,zero_add]
    obtain ⟨xs,H,tr,cost,ok,pres⟩ := prev
    refine ⟨xs,H,tr,cost,ok,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with he | he
    · rw [he]; exact pres x atx
    · exact pres z he
  have h1 : Q 1 := by
    apply across_interval C hc cv Q h0
    rintro t u ht hu hm a j k ⟨xs,H,tr,cost,ok,pres⟩
    have tt : t ∈ Set.Ico (0:ℝ) 1 := ⟨ht,hu.trans_le hm⟩
    have tu : u ∈ Set.Icc (0:ℝ) 1 := ⟨ht.trans hu.le,hm⟩
    have x0 := pres (line x y t) (List.mem_cons_self)
    have large := carrier_large (cover t ⟨ht,tt.2.le⟩) (avoid _ tt)
    have go := Trace.grow (y := address T p (line x y u)) tr x0 large
      a.property (g.carrier_sub a.property j) (g.carrier_sub a.property k)
    refine ⟨_,_,go,?_,?_,?_⟩
    · change dist (line x y t) (line x y u) + weight dist H = _
      rw [cost,← line_add x y ht hu]
      ring
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · rw [h]; exact carrier_rep (cover u tu)
      · exact ok _ h
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · rw [h];exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (pres z (List.mem_cons_of_mem _ h))
  simpa only [Q,line_one] using h1

theorem PlaneTree.subdivide (h : PlaneTree P K) (g : Embedded T p)
    (geo : Located T p P K) : Subdivision T p P (weight dist K) := by
  induction h with
  | root x =>
    have mem := geo.sites x List.mem_cons_self
    obtain ⟨a,ha,hx⟩ := region_cover mem
    refine ⟨[address T p x],[],Trace.root ha (g.carrier_sub ha hx),rfl,?_,?_⟩
    · intro z hz
      rw [List.mem_singleton.mp hz]
      exact carrier_rep mem
    · intro y hy
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self
  | @grow P K x _ atx y ih =>
    have old : Located T p P K :=
      ⟨fun _ hx => geo.sites _ (List.mem_cons_of_mem _ hx),
       fun _ he => geo.segments _ (List.mem_cons_of_mem _ he),
       fun _ he => geo.clear _ (List.mem_cons_of_mem _ he)⟩
    exact extend_edge g (ih old) atx (geo.segments (x,y) List.mem_cons_self)
      (geo.clear (x,y) List.mem_cons_self)

end Oct.Marked
