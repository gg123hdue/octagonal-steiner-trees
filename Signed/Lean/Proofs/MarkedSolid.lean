import MarkedValidity
import MarkedSteiner

/-!
A connected finite family of triangles or segments. A shortest path and
a network minimum exist just as for a polygon. The edge-comparison price
is monotone under inclusion, even when the larger label set contains
free labels. The space need not be a topological disk.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {D B : Complex V} {p : V → Plane} {f : Plane → E}

def Solid (D : Complex V) (p : V → Plane) : Prop :=
  ∀ x y : Point D, Joined (panel D) (develop D p) x y

theorem Polygon.solid (g : Polygon D) (p : V → Plane) : Solid D p := g.joined p

theorem singleton_solid (a : Finset V) (p : V → Plane) : Solid {a} p := by
  intro x y
  exact (Route.one (face:=panel {a}) (dev:=develop {a} p) (x:=x) (y:=y)
    ⟨a,mem_singleton_self _⟩ (singleton_simplex x.property) (singleton_simplex y.property)).joined

theorem Solid.travel (g : Solid D p) : Travel (pathDist D p) :=
  ⟨intrinsic_self _ _,fun _ _ => (g _ _).comm,fun _ _ => (g _ _).nonneg,
   fun i j k => (g i j).triangle (g j k)⟩

theorem Solid.minimum (g : Solid D p) (A : Finset (Label D)) :
    ∃ K, Network (A.image (asPoint D)) K ∧ weight (pathDist D p) K = markedS D p A := by
  obtain ⟨K,h,c,_⟩ := network_min g.travel
    (continuous_intrinsic closed_panel panel_cover (continuous_develop D p) g)
    (A.image (asPoint D))
  exact ⟨K,h,c⟩

theorem Solid.wire_sym (g : Solid D p) (f : Plane → E) :
    ∀ i j, wire D p f i j = wire D p f j i :=
  fun _ _ => ((g _ _).changeDev (f ∘ develop D p)).comm

def includeLabel (sub : B ⊆ D) (i : Label B) : Label D := ⟨i.val,vertex_mono sub i.property⟩

theorem Solid.price_le (g : Solid D p) (h : Solid B p) (sub : B ⊆ D)
    (f : Plane → E) (A : Finset (Label B)) :
    MST.price (wire D p f) (A.image (includeLabel sub)) ≤ MST.price (wire B p f) A := by
  apply MST.price_map (h.wire_sym f) (g.wire_sym f)
  intro i j
  have ji := (h (asPoint B i) (asPoint B j)).changeDev (f ∘ develop B p)
  apply ji.lower
  intro l c r
  obtain ⟨k,s⟩ := r.inclusion sub
  exact s.bound

theorem Solid.direct (g : Solid D p) {x y : Point D} {a : Finset V}
    (ha : a ∈ D) (hx : x.val ∈ simplex a) (hy : y.val ∈ simplex a) :
    pathDist D p x y = dist (develop D p x) (develop D p y) :=
  le_antisymm (Route.one (face:=panel D) (dev:=develop D p) (x:=x) (y:=y)
    ⟨a,ha⟩ hx hy).bound (g x y).chord

theorem dirac_hits (v : V) : dirac v ∈ realization D ↔ v ∈ vertices D := by
  constructor
  · rintro ⟨a,ha,z⟩
    apply in_vertices ha
    by_contra hn
    have e := z.2.1 v hn
    simp [dirac] at e
  · intro hv
    exact (asPoint D ⟨v,hv⟩).property

theorem Solid.project_net {r : Point D → Point B} {q : Label D → Label B}
    (h : Solid B p) (A : Finset (Label D)) {K : List (Point D × Point D)}
    (n : Network (A.image (asPoint D)) K)
    (fix : ∀ i, r (asPoint D i) = asPoint B (q i)) :
    markedS B p (A.image q) ≤ weight (pathDist B p) (push r K) := by
  have a := n.image r
  rw [image_image,show r ∘ asPoint D = asPoint B ∘ q from funext fix,← image_image] at a
  exact steiner_le h.travel a

/-- A connected network on a union controls the combined costs of two
projections whenever the sum of their step lengths is bounded. -/
theorem Solid.both {L R : Complex V} (g : Solid D p) (h : Solid L p) (k : Solid R p)
    (r : Point D → Point L) (s : Point D → Point R)
    (left : Label D → Label L) (right : Label D → Label R)
    (fl : ∀ i, r (asPoint D i) = asPoint L (left i))
    (fr : ∀ i, s (asPoint D i) = asPoint R (right i))
    (step : ∀ a ∈ D, ∀ x y : Point D, x.val ∈ simplex a → y.val ∈ simplex a →
      pathDist L p (r x) (r y) + pathDist R p (s x) (s y) ≤
        dist (develop D p x) (develop D p y))
    (A : Finset (Label D)) :
    markedS L p (A.image left) + markedS R p (A.image right) ≤ markedS D p A := by
  have cost (x y : Point D) :
      pathDist L p (r x) (r y) + pathDist R p (s x) (s y) ≤ pathDist D p x y := by
    apply (g x y).lower
    intro l c route
    induction route with
    | nil => rw [h.travel.refl,k.travel.refl,add_zero]
    | @step x z y l c i hx hz _ ih =>
      linarith [step _ i.property x z hx hz,h.travel.tri (r x) (r z) (r y),
        k.travel.tri (s x) (s z) (s y)]
  have funds (K : List (Point D × Point D)) :
      weight (pathDist L p) (push r K) + weight (pathDist R p) (push s K) ≤
        weight (pathDist D p) K := by
    induction K with
    | nil => simp [push,weight]
    | cons e W ih =>
      simp only [push,weight,List.map_cons,List.sum_cons] at ih ⊢
      linarith [cost e.1 e.2]
  obtain ⟨K,n,c⟩ := g.minimum A
  exact (add_le_add (h.project_net A n fl) (k.project_net A n fr)).trans
    ((funds K).trans_eq c)

end Oct.Marked
