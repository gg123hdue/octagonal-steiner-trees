import MarkedRealize
import OctBottle
/-!
Connectivity of the concrete polygon, attained paths, and the transfer
of intrinsic and bottleneck distances to marked labels.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
variable {V : Type*} [DecidableEq V] {D : Complex V}

theorem Polygon.spread (g : Polygon D) (P : V → Prop)
    (edge : ∀ f ∈ D, ∀ u ∈ f, ∀ v ∈ f, P u → P v) :
    ∀ i ∈ vertices D, ∀ j ∈ vertices D, P i → P j := by
  induction g with
  | @start a _ =>
    intro i hi j hj
    exact edge a (by simp) i (by simpa [mem_vertices] using hi)
      j (by simpa [mem_vertices] using hj)
  | @ear D a e v _ ha he sub _ _ ih =>
    have old : ∀ i ∈ vertices D, ∀ j ∈ vertices D, P i → P j :=
      ih fun f hf => edge f (Finset.mem_insert_of_mem hf)
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    have oldq := in_vertices ha (sub hq)
    have newq : q ∈ insert v e := Finset.mem_insert_of_mem hq
    have leg := edge (insert v e) (Finset.mem_insert_self _ _)
    intro i hi j hj pi
    obtain ⟨b,hb,ib⟩ := mem_vertices.mp hi
    obtain ⟨c,hc,jc⟩ := mem_vertices.mp hj
    have pq : P q := by
      rcases Finset.mem_insert.mp hb with eq|hc'
      · subst b
        exact leg i ib q newq pi
      · exact old i (in_vertices hc' ib) q oldq pi
    rcases Finset.mem_insert.mp hc with eq|hc'
    · subst c
      exact leg q newq j jc pq
    · exact old q oldq j (in_vertices hc' jc) pq

theorem Polygon.joined (g : Polygon D) (p : V → Plane) (x y : Point D) :
    Joined (panel D) (develop D p) x y := by
  let P : V → Prop := fun v => ∃ z : Point D, z.val = dirac v ∧
    Joined (panel D) (develop D p) x z
  have step : ∀ a ∈ D, ∀ u ∈ a, ∀ v ∈ a, P u → P v := by
    rintro a ha u hu v hv ⟨z,hz,w⟩
    let j : Label D := ⟨v,in_vertices ha hv⟩
    have first : z ∈ panel D ⟨a,ha⟩ := by
      change z.val ∈ simplex a
      rw [hz]
      exact dirac_mem hu
    have last : asPoint D j ∈ panel D ⟨a,ha⟩ := dirac_mem hv
    exact ⟨asPoint D j,rfl,w.trans (Route.one _ first last).joined⟩
  obtain ⟨a,ha,hx⟩ := x.property
  obtain ⟨b,hb,hy⟩ := y.property
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<a.card by rw [g.card _ ha];decide)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<b.card by rw [g.card _ hb];decide)
  let i : Label D := ⟨u,in_vertices ha hu⟩
  have pu : P u := ⟨asPoint D i,rfl,
    (Route.one (face:=panel D) ⟨a,ha⟩ hx (dirac_mem hu)).joined⟩
  obtain ⟨z,hz,w⟩ := g.spread P step u (in_vertices ha hu) v (in_vertices hb hv) pu
  have zi : z.val ∈ simplex b := by rw [hz];exact dirac_mem hv
  exact w.trans (Route.one (face := panel D) ⟨b,hb⟩ zi hy).joined

theorem Polygon.attained (g : Polygon D) (p : V → Plane) (x y : Point D) :
    ∃ l : List (Face D), l.Nodup ∧
      Route (panel D) (develop D p) x y l (pathDist D p x y) :=
  (g.joined p x y).attained closed_panel (continuous_develop D p)

theorem Polygon.continuous (g : Polygon D) (p : V → Plane) :
    Continuous (fun z : Point D × Point D => pathDist D p z.1 z.2) :=
  continuous_intrinsic closed_panel panel_cover (continuous_develop D p) (g.joined p)

theorem Polygon.perturb (g : Polygon D) {p p' : V → Plane} {ε : ℝ}
    (he : ∀ i ∈ vertices D, dist (p i) (p' i) ≤ ε) (x y : Point D) :
    |pathDist D p' x y - pathDist D p x y| ≤ 2 * D.card * ε := by
  have h := (g.joined p x y).perturb (develop D p') (develop_motion he)
  simpa only [Face,Fintype.card_coe,pathDist] using h

def labelDist (D : Complex V) (p : V → Plane) (i j : Label D) :=
  pathDist D p (asPoint D i) (asPoint D j)

theorem Polygon.label_chord (g : Polygon D) (p : V → Plane) (i j : Label D) :
    dist (p i.val) (p j.val) ≤ labelDist D p i j := by
  simpa only [develop_vertex,pathDist,labelDist] using (g.joined p (asPoint D i) (asPoint D j)).chord

theorem Polygon.bottle_motion (g : Polygon D) {p p' : V → Plane} {ε : ℝ}
    (ep : 0 ≤ ε) (he : ∀ i ∈ vertices D, dist (p i) (p' i) ≤ ε) (x y : Label D) :
    |MST.bottle (labelDist D p') x y - MST.bottle (labelDist D p) x y|
      ≤ 2 * D.card * ε := by
  have hc : 0 ≤ 2 * (D.card : ℝ) * ε := by positivity
  have bound (i j : Label D) :
      |labelDist D p' i j - labelDist D p i j| ≤ 2 * D.card * ε :=
    g.perturb he _ _
  have h₁ := @MST.bottle_map_bound (Label D) (Label D) (labelDist D p)
    (labelDist D p') _ id 1 _ zero_le_one hc
    (fun i j => by dsimp; linarith [(abs_le.mp (bound i j)).2]) x y
  have h₂ := @MST.bottle_map_bound (Label D) (Label D) (labelDist D p')
    (labelDist D p) _ id 1 _ zero_le_one hc
    (fun i j => by dsimp; linarith [(abs_le.mp (bound i j)).1]) x y
  simp only [id_eq,one_mul] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Oct.Marked
