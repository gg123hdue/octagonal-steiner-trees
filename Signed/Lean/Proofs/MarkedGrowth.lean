import MarkedPolygon
import MarkedCut

/-!
Lift a subdivided plane tree. Source points carry their minimal simplicial
support. An attachment can branch at an edge or in a face. A source vertex
is allowed as a leaf only. The representative chosen for a point in the
growing tree is always in the current polygon, not just in its development.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

abbrev Spot (V E : Type*) := Finset V × E

variable {V E : Type*} [DecidableEq V]

def under (x : Spot (Copy V) E) : Spot V E := (source x.1,x.2)

/-- Root the subdivided tree away from its leaves. The trace data contain
only plane faces, with no lifted faces, labels, or preselected disk. -/
inductive Trace (T : Complex V) : List (Spot V E) → List (E × E) → Prop
  | root {a : Finset V} {x : Spot V E} (ha : a ∈ T) (hx : x.1 ⊆ a) :
      Trace T [x] []
  | grow {xs : List (Spot V E)} {K : List (E × E)}
      {x y : Spot V E} {a : Finset V}
      (prev : Trace T xs K) (atx : x ∈ xs) (interior : 2 ≤ x.1.card)
      (ha : a ∈ T) (hx : x.1 ⊆ a) (hy : y.1 ⊆ a) :
      Trace T (y :: xs) ((x.2,y.2) :: K)

variable {T : Complex V} {D : Complex (Copy V)} {xs : List (Spot V E)}
variable {K : List (E × E)} {H : List (Spot (Copy V) E × Spot (Copy V) E)}
variable {o : Spot (Copy V) E}

/-- The stored edges project in order, and every old vertex has a connected
representative in the disk. Repeated plane locations are permitted. -/
structure Drawing (D : Complex (Copy V)) (xs : List (Spot V E))
    (K : List (E × E)) (H : List (Spot (Copy V) E × Spot (Copy V) E))
    (o : Spot (Copy V) E) : Prop where
  projects : push Prod.snd H = K
  edges : ∀ e ∈ H, under e.1 ∈ xs ∧ under e.2 ∈ xs ∧
    ∃ a ∈ D, e.1.1 ⊆ a ∧ e.2.1 ⊆ a
  sites : ∀ x ∈ xs, ∃ z : Spot (Copy V) E, under z = x ∧
    (∃ a ∈ D, z.1 ⊆ a) ∧ Linked H o z

theorem Linked.cons {Y : Type*} {x y : Y} {G : List (Y × Y)} (h : Linked G x y)
    (e : Y × Y) : Linked (e :: G) x y :=
  fun P f => h P (fun t ht => f t (List.mem_cons_of_mem _ ht))

/-- Combinatorial unfolding, allowing every edge occurrence to select a
different copy of its plane triangle. -/
theorem Trace.lift (tr : Trace T xs K) (g : TriMesh T) :
    ∃ D H o, Sheet T D ∧ Drawing D xs K H o := by
  induction tr with
  | @root a x ha hx =>
    obtain ⟨A,d,eq⟩ := g.start ha
    obtain ⟨e,he,ee⟩ := copy_support (a := A) (t := x.1) (eq.symm ▸ hx)
    refine ⟨{A},[],(e,x.2),d,rfl,?_,?_⟩
    · simp
    · intro u hu
      have h : u=x := by simpa using hu
      subst u
      exact ⟨(e,x.2),Prod.ext ee rfl,⟨A,by simp,he⟩,fun _ _ => Iff.rfl⟩
  | @grow xs K x y a _ atx inside ha hx hy ih =>
    obtain ⟨D,H,o,d,h⟩ := ih
    obtain ⟨u,hu,⟨old,oldD,sub⟩,link⟩ := h.sites x atx
    have ux : source u.1 = x.1 := congrArg Prod.fst hu
    have val : u.2 = x.2 := congrArg Prod.snd hu
    obtain ⟨B,inc,db,A,haB,eqA,subu⟩ := d.follow g oldD sub
      (by rw [ux];exact inside) ha (by rw [ux];exact hx)
    obtain ⟨s,hs,src⟩ := copy_support (a := A) (t := y.1) (eqA.symm ▸ hy)
    let v : Spot (Copy V) E := (s,y.2)
    have hv : under v=y := Prod.ext src rfl
    refine ⟨B,(u,v) :: H,o,db,?_,?_,?_⟩
    · change (u.2,y.2) :: push Prod.snd H = _
      rw [val,h.projects]
    · intro e he
      rcases List.mem_cons.mp he with h0|h0
      · subst e
        exact ⟨List.mem_cons_of_mem _ (hu.symm ▸ atx),
          List.mem_cons.mpr (.inl hv),A,haB,subu,hs⟩
      · obtain ⟨l,r,a',m,q⟩ := h.edges e h0
        exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r,a',inc m,q⟩
    · intro z hz
      rcases List.mem_cons.mp hz with h0|h0
      · subst z
        exact ⟨v,hv,⟨A,haB,hs⟩,(link.cons (u,v)).trans (linked_edge (by simp))⟩
      · obtain ⟨w,hw,⟨a',m,q⟩,lk⟩ := h.sites z h0
        exact ⟨w,hw,⟨a',inc m,q⟩,lk.cons _⟩

/-- An abstract face consists of its accepted positions with the specified
vertex support. A geometric realization can use positive barycentric weights
on the support. -/
def charts (D : Complex V) (accept : Finset V → E → Prop)
    (a : {e // e ∈ D}) : Set (Spot V E) := {x | x.1 ⊆ a.val ∧ accept x.1 x.2}

def vertexSpot (p : V → E) (v : V) : Spot V E := ({v},p v)

def copyAccept (accept : Finset V → E → Prop) (u : Finset (Copy V)) (p : E) :=
  accept (source u) p

/-- On the lifted edges, every step is in a common abstract face, hence
the intrinsic cost of the entire prescribed network agrees exactly. -/
theorem Drawing.cost [PseudoMetricSpace E] (h : Drawing D xs K H o)
    {accept : Finset V → E → Prop} (valid : ∀ z ∈ xs, accept z.1 z.2) :
    weight (intrinsic (charts D (copyAccept accept)) Prod.snd) H = weight dist K := by
  rw [← h.projects]
  unfold weight push
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨a,b,t,ht,m,n⟩ := h.edges e he
  exact intrinsic_same_face (face := charts D (copyAccept accept))
    (dev := Prod.snd) ⟨t,ht⟩ ⟨m,valid _ a⟩ ⟨n,valid _ b⟩

/-- A terminal at an original vertex is lifted to an actual copied vertex.
The linearity here is only in the source projection, never in an assumed
choice of global lifts. -/
theorem Drawing.lift_vertex (h : Drawing D xs K H o) (d : Sheet T D) (g : TriMesh T)
    (p : V → E) (v : V) (hv : vertexSpot p v ∈ xs) :
    ∃ w ∈ vertices D, w.1 = v ∧ Linked H o (vertexSpot (fun z => p z.1) w) := by
  obtain ⟨z,hz,⟨a,ha,sub⟩,link⟩ := h.sites _ hv
  have eq : source z.1 = {v} := congrArg Prod.fst hz
  have pos : z.2 = p v := congrArg Prod.snd hz
  have one : z.1.card = 1 := by rw [← d.card_subset g ha sub,eq,Finset.card_singleton]
  obtain ⟨w,ew⟩ := Finset.card_eq_one.mp one
  have pr : w.1=v := by simpa [ew,source] using eq
  have ez : vertexSpot (fun t : Copy V => p t.1) w = z :=
    Prod.ext ew.symm ((congrArg p pr).trans pos.symm)
  exact ⟨w,mem_vertices.mpr ⟨a,ha,sub (by simp [ew])⟩,pr,ez.symm ▸ link⟩

end Oct.Marked
