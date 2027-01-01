import OctUnfoldGrow
import OctUnfoldDecode

/-! The retained drawing is vertexwise, not just a witness for the total
cost. Its marks retract to the terminal metric by the frame map. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Lattice Oct.Smooth Finset
open scoped Classical
variable {V : Type} [DecidableEq V] {T : Complex V} {p : V → Plane}
    {D B : Complex (Copy V)} {x y z : Plane} {a b c : Finset (Copy V)}

open Outer
variable {I : Type} [DecidableEq I] [Fintype I] {f : I → Plane}
    {P : List Plane} {K : List (Plane × Plane)}

structure DrawingOf (f : I → Plane) (P : List Plane) (K : List (Plane × Plane))
    (D : Complex V) (p : V → Plane) (m : I → Label D) (U : Plane → Point D) : Prop where
  poly : Polygon D
  pos : Positive D p
  corners : ∀ i, U (f i) = asPoint D (m i)
  coords : ∀ x ∈ P, develop D p (U x) = x
  cost : ∀ e ∈ K, gauge D (Plane.pt ∘ p) (U e.1) (U e.2) ≤ total e.1 e.2
  price : MST.price (planeDist f) univ ≤ MST.price (labelDist D p) (univ.image m)

theorem choose_marks {W : Plane → Finset (Copy V)} {u : Spot (Copy V) Plane → Point D}
    (g : TriMesh T) (emb : Embedded T p) (h : Placed T p D P K W) (r : Reads T p D u)
    (v : V) (hv : v ∈ vertices T) (seen : p v ∈ P) :
    ∃ i : Label D, i.val.1 = v ∧ u (W (p v),p v) = asPoint D i := by
  obtain ⟨i,same,eq⟩ := (h.site _ seen).vertex g h.sheet emb hv
  exact ⟨i,same,by rw [eq,←r.mark i];simp only [vertexSpot,pull,same]⟩

theorem price_lift {τ : I → V} {ρ : V → I} {m : I → Label D} {root : I}
    (s : Sheet T D) (g : Frame p τ ρ root) (names : ∀ i, (m i).val.1 = τ i) :
    MST.price (terminalDist p τ) univ ≤ MST.price (labelDist D (pull p)) (univ.image m) := by
  have ret (i : I) : project ρ (m i) = i := by rw [project,names,g.section_id]
  have short (i j : Label D) :
      terminalDist p τ (project ρ i) (project ρ j) ≤ labelDist D (pull p) i j :=
    (g.short i.val.1 j.val.1).trans (s.polygon.label_chord (pull p) i j)
  have sym : ∀ i j, terminalDist p τ i j = terminalDist p τ j i := fun _ _ => dist_comm _ _
  have h := MST.price_map (s.polygon.label_symm (pull p)) sym
    (project ρ) short (univ.image m)
  rw [Finset.image_image,
    Finset.image_congr (show Set.EqOn (project ρ ∘ m) id (↑(univ : Finset I)) from
       fun i _ => ret i), Finset.image_id] at h
  exact h

theorem framed {τ : I → V} {ρ : V → I} {root : I}
    (g : TriMesh T) (emb : Embedded T p) (loc : Marked.Located T p P K) (fr : Frame p τ ρ root)
    (ver : ∀ i, τ i ∈ vertices T) (tree : PlaneTree P K) (ds : P.Nodup)
    (sites : ∀ i, p (τ i) ∈ P) :
    ∃ (D : Complex (Copy V)), ∃ q m U, DrawingOf (p ∘ τ) P K D q m U := by
  obtain ⟨D,W,w⟩ := grow g emb tree ds loc
  obtain ⟨u,r⟩ := decode (p:=p) g w.sheet
  choose m names marks using fun i => choose_marks g emb w r _ (ver i) (sites i)
  refine ⟨D,pull p,m,fun x => u (W x,x),?_⟩
  constructor
  · exact w.sheet.polygon
  · exact w.sheet.positive g emb
  · exact marks
  · exact fun x hx => (r.spot (w.site _ hx)).2
  · intro e he
    obtain ⟨l,b⟩ := tree.endpoints e he
    exact (w.edge e he).cost r w.sheet (w.site _ l) (w.site _ b)
  · have z := price_lift (p:=p) (m:=m) w.sheet fr names
    rw [show terminalDist p τ = planeDist (p ∘ τ) by rfl] at z
    exact z

theorem draw (h : Straight f P K) (ds : P.Nodup) (root : I) :
    ∃ (D : Complex (Copy (Nodes I))), ∃ p m U, DrawingOf f P K D p m U := by
  obtain ⟨R,T,g,emb,loc,fr,ver⟩ := h.prepare root
  have r := framed g emb loc fr ver h.tree ds h.sites
  rw [show places R f ∘ Sum.inr = f by funext i; rfl] at r
  exact r

end Oct.Unfold

#print axioms Oct.Unfold.draw
