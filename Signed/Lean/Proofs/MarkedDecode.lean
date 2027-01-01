import MarkedGrowth
import MarkedMetric
import Mathlib.Tactic.Choose

/-!
Convert the finite incidence unfolding into the barycentric point space.
In particular, positive affine weights and distance behavior on triangles
are not postulated for the output network.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}

def Represents (p : V → Plane) (s : Finset V) (x : Plane) : Prop :=
  ∃ w ∈ simplex s, evaluate p s w = x

def pull (p : V → Plane) (i : Copy V) : Plane := p i.1

omit [DecidableEq V] in
theorem Represents.onFace {a b : Finset V} {x : Plane}
    (h : Represents p a x) (ab : a ⊆ b) : Represents p b x := by
  obtain ⟨w,hw,g⟩ := h
  exact ⟨w,simplex_subset ab hw,(evaluate_subset p ab hw).symm.trans g⟩

theorem vertex_represents (p : V → Plane) (v : V) : Represents p {v} (p v) :=
  ⟨dirac v,dirac_mem (by simp),vertex_eval p (by simp)⟩

theorem simplex_singleton {v : V} {w : V → ℝ} (h : w ∈ simplex {v}) : w = dirac v := by
  funext i
  by_cases hi : i = v
  · subst i
    simpa [dirac] using h.2.2
  · simp [h.2.1 i (by simpa using hi),dirac,hi]

theorem Represents.vertex {x : Plane} {v : V} (h : Represents p {v} x) : p v=x := by
  obtain ⟨w,hw,e⟩ := h
  rw [simplex_singleton hw, vertex_eval p (Finset.mem_singleton_self _)] at e
  exact e

/-- Transfer the original coefficients, using the chosen copy of each vertex. -/
theorem Represents.transfer {s : Finset (Copy V)} {x : Plane}
    (h : Represents p (source s) x) (hinj : Set.InjOn Prod.fst (s : Set (Copy V))) :
    Represents (pull p) s x := by
  obtain ⟨w,hw,hx⟩ := h
  let z : Copy V → ℝ := fun v => if v ∈ s then w v.1 else 0
  have hz : ∀ i ∈ s, z i = w i.1 := fun i hi => by simp [z,hi]
  refine ⟨z, ⟨?_,?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · rw [hz i hi]; exact hw.1 _
    · simp [z,hi]
  · intro i hi
    simp [z,hi]
  · exact (Finset.sum_congr rfl hz).trans ((Finset.sum_image hinj).symm.trans hw.2.2)
  · rw [← hx]
    apply Plane.ext
    simp only [evaluate,pull,source,Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun i hi => by rw [hz i hi]

theorem Polygon.inhabited (d : Polygon D) : Nonempty (Point D) := by
  obtain ⟨a,ha⟩ : D.Nonempty := by
    cases d with
    | start => exact Finset.singleton_nonempty _
    | ear => exact Finset.insert_nonempty _ _
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<a.card by rw [d.card a ha];decide)
  exact ⟨asPoint D ⟨v,in_vertices ha hv⟩⟩

/-- A single choice on every abstract spot suffices, including repeated
junctions. Arbitrary values outside the domain are never used. -/
theorem Polygon.decode (d : Polygon D) (p : V → Plane) :
    ∃ f : Spot V Plane → Point D,
      (∀ z, (∃ a ∈ D, z.1 ⊆ a) → Represents p z.1 z.2 →
        (f z).val ∈ simplex z.1 ∧ develop D p (f z) = z.2) ∧
      ∀ i : Label D, f (vertexSpot p i.val) = asPoint D i := by
  classical
  have per (z : Spot V Plane) : ∃ x : Point D,
      (∃ a ∈ D, z.1 ⊆ a) → Represents p z.1 z.2 →
        x.val ∈ simplex z.1 ∧ develop D p x = z.2 := by
    by_cases legal : (∃ a ∈ D, z.1 ⊆ a) ∧ Represents p z.1 z.2
    · obtain ⟨⟨a,ha,h⟩,w,hw,e⟩ := legal
      exact ⟨⟨w,a,ha,simplex_subset h hw⟩,fun _ _ =>
        ⟨hw,(evaluate_subset p (h.trans (in_vertices ha)) hw).symm.trans e⟩⟩
    · exact ⟨Classical.choice d.inhabited,fun h q => (legal ⟨h,q⟩).elim⟩
  choose f hf using per
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨a,ha,hi⟩ := mem_vertices.mp i.property
  have q := hf (vertexSpot p i.val) ⟨a,ha,Finset.singleton_subset_iff.mpr hi⟩
    (vertex_represents p i.val)
  exact Subtype.ext (simplex_singleton q.1)

variable {T : Complex V} {B : Complex (Copy V)}
variable {xs : List (Spot V Plane)} {K : List (Plane × Plane)}
variable {H : List (Spot (Copy V) Plane × Spot (Copy V) Plane)} {o : Spot (Copy V) Plane}

theorem Drawing.realize (d : Drawing B xs K H o) (g : TriMesh T) (s : Sheet T B)
    (ok : ∀ a ∈ xs, Represents p a.1 a.2) :
    ∃ f : Spot (Copy V) Plane → Point B,
      weight (pathDist B (pull p)) (push f H) = weight dist K ∧
      ∀ i : Label B, f (vertexSpot (pull p) i.val) = asPoint B i := by
  obtain ⟨f,hf,hv⟩ := s.polygon.decode (pull p)
  refine ⟨f,?_,hv⟩
  have lift (a : Finset (Copy V)) (ha : a ∈ B) (z : Spot (Copy V) Plane)
      (hz : under z ∈ xs) (hz' : z.1 ⊆ a) :
      f z ∈ panel B ⟨a,ha⟩ ∧ develop B (pull p) (f z) = z.2 := by
    have repr : Represents p (source z.1) z.2 := ok _ hz
    obtain ⟨l,r⟩ := hf z ⟨a,ha,hz'⟩ (repr.transfer ((s.inj g ha).mono hz'))
    exact ⟨simplex_subset hz' l,r⟩
  rw [← d.projects]
  unfold weight push
  rw [List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨u,v,a,ha,l,r⟩ := d.edges e he
  obtain ⟨hx,xe⟩ := lift _ ha _ u l
  obtain ⟨hy,ye⟩ := lift _ ha _ v r
  change intrinsic (panel B) (develop B (pull p)) (f e.1) (f e.2) = dist e.1.2 e.2.2
  rw [intrinsic_same_face ⟨a,ha⟩ hx hy,xe,ye]

end Oct.Marked
