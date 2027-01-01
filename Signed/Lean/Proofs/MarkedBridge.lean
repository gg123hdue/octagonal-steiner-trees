import MarkedTree
import OctPrice

/-!
A straight drawing covered by an embedded triangulation lifts to a polygon.
The labels need not be distinct as developed points. Comparison of bottlenecks
uses every label before restricting to the marks. No bound on the number of
copies of one source vertex is required.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {V I : Type*} [DecidableEq V] {T : Complex V} {p : V → Plane}
  {P : List Plane} {K : List (Plane × Plane)} {τ : I → V} {ρ : V → I}

def terminalDist (p : V → Plane) (τ : I → V) (i j : I) : ℝ :=
  dist (p (τ i)) (p (τ j))

/-- Source vertices outside the terminals go to one terminal. One diameter
of clearance suffices. The construction may use twice that distance. -/
structure Frame (p : V → Plane) (τ : I → V) (ρ : V → I) (root : I) : Prop where
  section_id : ∀ i, ρ (τ i) = i
  far : ∀ v, (∃ i, v = τ i) ∨
    (ρ v = root ∧ ∀ i j, terminalDist p τ i j ≤ dist (p v) (p (τ j)))

omit [DecidableEq V] in
theorem Frame.short {root : I} (g : Frame p τ ρ root) (v w : V) :
    terminalDist p τ (ρ v) (ρ w) ≤ dist (p v) (p w) := by
  rcases g.far v with ⟨i,rfl⟩|⟨ev,hv⟩ <;>
    rcases g.far w with ⟨j,rfl⟩|⟨ew,hw⟩
  · rw [g.section_id, g.section_id]
    exact le_rfl
  · rw [g.section_id, dist_comm]
    simpa only [terminalDist,dist_comm] using hw (ρ w) i
  · rw [g.section_id]
    exact hv _ _
  · rw [ev,ew]
    simp only [terminalDist,dist_self,dist_nonneg]

theorem Polygon.label_symm {D : Complex V} (d : Polygon D) (p : V → Plane)
    (i j : Label D) : labelDist D p i j = labelDist D p j i :=
  (d.joined p (asPoint D i) (asPoint D j)).comm

/-- An output marked polygon and its connected network. All edges are charged
their actual intrinsic distance. -/
structure Lift (T : Complex V) (p : V → Plane) (τ : I → V) (c : ℝ)
    (D : Complex (Copy V)) (m : I → Label D) (L : List (Point D × Point D)) : Prop where
  sheet : Sheet T D
  names : ∀ i, (m i).val.1 = τ i
  connect : ∀ i j, Linked L (asPoint D (m i)) (asPoint D (m j))
  cost : weight (pathDist D (pull p)) L = c

theorem plane_lift (mesh : TriMesh T) (emb : Embedded T p)
    (tree : PlaneTree P K) (geo : Located T p P K)
    (term : ∀ i, τ i ∈ vertices T ∧ p (τ i) ∈ P) :
    ∃ D m L, Lift T p τ (weight dist K) D m L := by
  obtain ⟨xs,H,tr,hs,ok,pres⟩ := tree.subdivide emb geo
  obtain ⟨D,Q,o,s,d⟩ := tr.lift mesh
  obtain ⟨f,cost,vf⟩ := d.realize mesh s ok
  have names (i : I) : ∃ v : Label D, v.val.1 = τ i ∧
      Linked Q o (vertexSpot (pull p) v.val) := by
    have hit : vertexSpot p (τ i) ∈ xs := by
      simpa only [address,emb.at_vertex (term i).1,vertexSpot] using pres _ (term i).2
    obtain ⟨w,hw,e,link⟩ := d.lift_vertex s mesh p _ hit
    exact ⟨⟨w,hw⟩,e,link⟩
  choose m ret lnk using names
  refine ⟨D,m,push f Q,s,ret,?_,cost.trans hs⟩
  intro i j
  simpa only [vf] using (((lnk i).symm.trans (lnk j)).push f)

variable {D : Complex (Copy V)} {m : I → Label D} {L : List (Point D × Point D)}
  {c : ℝ} {root : I}

def project (ρ : V → I) (z : Label D) := ρ z.val.1

theorem Lift.retract (l : Lift T p τ c D m L) (g : Frame p τ ρ root) (i : I) :
    project ρ (m i) = i := by rw [project,l.names,g.section_id]

theorem Lift.short (l : Lift T p τ c D m L) (g : Frame p τ ρ root) (i j : Label D) :
    terminalDist p τ (project ρ i) (project ρ j) ≤ labelDist D (pull p) i j :=
  (g.short i.val.1 j.val.1).trans (l.sheet.polygon.label_chord (pull p) i j)

theorem Lift.injective (l : Lift T p τ c D m L) (g : Frame p τ ρ root) :
    Function.Injective m :=
  (show Function.LeftInverse (project ρ) m from l.retract g).injective

theorem Lift.bottle (l : Lift T p τ c D m L) (g : Frame p τ ρ root) (i j : I) :
    MST.bottle (terminalDist p τ) i j ≤ MST.bottle (labelDist D (pull p)) (m i) (m j) := by
  simpa only [l.retract g] using MST.bott_map (project ρ) (l.short g) (m i) (m j)

theorem Lift.price [DecidableEq I] (l : Lift T p τ c D m L) (g : Frame p τ ρ root)
    (s : Finset I) :
    MST.price (terminalDist p τ) s ≤ MST.price (labelDist D (pull p)) (s.image m) := by
  have sym : ∀ i j, terminalDist p τ i j = terminalDist p τ j i := fun _ _ => dist_comm _ _
  have h := MST.price_map (l.sheet.polygon.label_symm (pull p)) sym
    (project ρ) (l.short g) (s.image m)
  rw [Finset.image_image,
    Finset.image_congr (show Set.EqOn (project ρ ∘ m) id (↑s) from
       fun i _ => l.retract g i), Finset.image_id] at h
  exact h

end Oct.Marked
