import MarkedReplace
import MarkedMinimum
import OctPrice

/-!
All labels, including the unmarked ones, survive a two-sided replacement.
Use the same relabelling for every norm. One-sided maps suffice for each
cost comparison, so no inverse is assumed on a collapsed face.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {P Q R D D' : Complex V} {p : V → Plane} {f : Plane → E}

def rename (e : vertices D = vertices D') (i : Label D) : Label D' :=
  ⟨i.val,e ▸ i.property⟩

@[simp] theorem rename_back (e : vertices D = vertices D') (i : Label D) :
    rename e.symm (rename e i) = i := rfl

theorem rename_image (e : vertices D = vertices D') (s : Finset (Label D)) :
    (s.image (rename e)).image (rename e.symm) = s := by
  rw [image_image]
  exact image_id

theorem union_vertices (R P : Complex V) :
    vertices (R ∪ P) = vertices R ∪ vertices P := by
  ext i
  simp only [mem_vertices,mem_union]
  grind

theorem Network.image {X Y : Type*} [DecidableEq Y] {A : Finset X} {K : List (X × X)}
    (h : Network A K) (g : X → Y) : Network (A.image g) (push g K) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact (h i hi j hj).push g

def markedS (D : Complex V) (p : V → Plane) (A : Finset (Label D)) :=
  steiner (pathDist D p) (A.image (asPoint D))

def wire (D : Complex V) (p : V → Plane) (f : Plane → E) :=
  marksMetric (panel D) (f ∘ develop D p) (asPoint D)

theorem Polygon.wire_sym (h : Polygon D) (p : V → Plane) (f : Plane → E) :
    ∀ i j, wire D p f i j = wire D p f j i := fun _ _ =>
  ((h.joined p _ _).changeDev (f ∘ develop D p)).comm

variable {r : Point (R ∪ P) → Point (R ∪ Q)}

theorem Replacement.label (h : Replacement R P Q p r)
    (e : vertices (R ∪ P) = vertices (R ∪ Q)) (i : Label (R ∪ P)) :
    r (asPoint _ i) = asPoint _ (rename e i) :=
  Subtype.ext (h.fixed _ (asPoint _ (rename e i)).property)

theorem Replacement.wire_le (h : Replacement R P Q p r)
    (d : Polygon (R ∪ P)) (g : chordal Q p f)
    (e : vertices (R ∪ P) = vertices (R ∪ Q)) (i j : Label (R ∪ P)) :
    wire (R ∪ Q) p f (rename e i) (rename e j) ≤ wire (R ∪ P) p f i j := by
  have a := h.short g ((d.joined p (asPoint _ i) (asPoint _ j)).changeDev (f ∘ develop _ p))
  rw [h.label e,h.label e] at a
  exact a.2

theorem Replacement.steiner_le (h : Replacement R P Q p r)
    (d : Polygon (R ∪ P)) (d' : Polygon (R ∪ Q)) (g : chordal Q p id)
    (e : vertices (R ∪ P) = vertices (R ∪ Q)) (A : Finset (Label (R ∪ P))) :
    markedS (R ∪ Q) p (A.image (rename e)) ≤ markedS (R ∪ P) p A := by
  obtain ⟨K,net,c,_⟩ := d.steiner_min p (A.image (asPoint _))
  have proj := net.image r
  have fixed : r ∘ asPoint (R ∪ P) = asPoint (R ∪ Q) ∘ rename e := funext (h.label e)
  rw [image_image,fixed,← image_image] at proj
  refine (Oct.Marked.steiner_le (d'.travel p) proj).trans (le_trans ?_ c.le)
  exact weight_mono _ _ fun _ _ => (h.short g (d.joined p _ _)).2

/-- Local geometric checks sufficient for a global replacement. -/
structure Swap (R P Q : Complex V) (p : V → Plane) : Prop where
  labels : vertices P = vertices Q
  cover : region P p = region Q p
  toQ : Interface R P Q
  toP : Interface R Q P

theorem Swap.vertices_eq (h : Swap R P Q p) :
    vertices (R ∪ P) = vertices (R ∪ Q) := by
  rw [union_vertices,union_vertices,h.labels]

theorem Swap.wires (h : Swap R P Q p) (d : Polygon (R ∪ P)) (d' : Polygon (R ∪ Q))
    (old : chordal P p f) (new : chordal Q p f) (i j : Label (R ∪ P)) :
    wire (R ∪ Q) p f (rename h.vertices_eq i) (rename h.vertices_eq j) =
      wire (R ∪ P) p f i j := by
  obtain ⟨r,g⟩ := h.toQ.replace h.cover.subset
  obtain ⟨r',g'⟩ := h.toP.replace h.cover.symm.subset
  exact le_antisymm (g.wire_le d new h.vertices_eq i j)
    (g'.wire_le d' old h.vertices_eq.symm (rename h.vertices_eq i) (rename h.vertices_eq j))

theorem Swap.price (h : Swap R P Q p) (d : Polygon (R ∪ P)) (d' : Polygon (R ∪ Q))
    (old : chordal P p f) (new : chordal Q p f) (A : Finset (Label (R ∪ P))) :
    MST.price (wire (R ∪ Q) p f) (A.image (rename h.vertices_eq)) =
      MST.price (wire (R ∪ P) p f) A := by
  obtain ⟨r,g⟩ := h.toQ.replace h.cover.subset
  obtain ⟨r',g'⟩ := h.toP.replace h.cover.symm.subset
  exact MST.price_retract (d.wire_sym p f) (d'.wire_sym p f)
    (rename h.vertices_eq) (rename h.vertices_eq.symm)
    (g.wire_le d new _) (g'.wire_le d' old _) (fun _ _ => rfl)

theorem Swap.steiner (h : Swap R P Q p) (d : Polygon (R ∪ P)) (d' : Polygon (R ∪ Q))
    (old : chordal P p id) (new : chordal Q p id) (A : Finset (Label (R ∪ P))) :
    markedS (R ∪ Q) p (A.image (rename h.vertices_eq)) = markedS (R ∪ P) p A := by
  obtain ⟨r,g⟩ := h.toQ.replace h.cover.subset
  obtain ⟨r',g'⟩ := h.toP.replace h.cover.symm.subset
  have rev := g'.steiner_le d' d old h.vertices_eq.symm (A.image (rename h.vertices_eq))
  rw [rename_image] at rev
  exact le_antisymm (g.steiner_le d d' new _ A) rev

end Oct.Marked
