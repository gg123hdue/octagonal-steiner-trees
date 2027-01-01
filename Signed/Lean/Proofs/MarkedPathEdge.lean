import MarkedInner
import MarkedPropagation
import MarkedSelect
import MotionSegment

/-!
Every smooth optimal edge admits a continuous lifted straight segment.
Its open part avoids every exposed side: otherwise the entire edge
lies on that side, contradicting the existence of an interior endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Pressure Filter
open scoped Topology Classical

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {n : ℕ} {hp : Positive T.faces (Mesh.placement p)} {K : List (T.Pt × T.Pt)}
  {s : Finset V} {x y : T.Pt} {γ : ℝ → T.Pt}

theorem Chord.regular (c : Chord (T.surface n p hp) x y γ)
    (clean : (T.surface n p hp).Clear x y) (inside : T.Interior x ∨ T.Interior y) :
    T.StraightEdge p x y γ := by
  refine ⟨c.start,c.finish,c.cont,c.line,?_⟩
  intro t ht
  refine ⟨c.unlabelled clean ht,?_⟩
  intro i j ne side k
  obtain ⟨u,w⟩ := side_wall hp ne side
  let F := fun z => dot u (T.coords p z)
  let W : Set T.Pt := {z | z.val ∈ simplex {i,j}}
  have cl : IsClosed W := (closed_simplex _).preimage continuous_subtypeVal
  have line (v) (hv : v ∈ Set.Icc (0:ℝ) 1) : F (γ v) = (1-v)*F x + v*F y := by
    have e : T.coords p (γ v) = mix v (T.coords p x) (T.coords p y) := c.line v hv
    unfold F
    rw [e,mix,dot_add',dot_smul',dot_smul']
  have whole : ∀ v ∈ Set.Icc (0:ℝ) 1, γ v ∈ W :=
    contact_propagates (F:=F) c.cont cl line ht k w.full
      (fun v hv hv' => w.near _ hv' (c.unlabelled clean hv))
  rcases inside with a|b
  · exact a.2 i j ne side (show x ∈ W by rw [← c.start];exact whole 0 ⟨le_rfl,zero_le_one⟩)
  · exact b.2 i j ne side (show y ∈ W by rw [← c.finish];exact whole 1 ⟨zero_le_one,le_rfl⟩)

theorem SmoothNet.regular (h : SmoothNet (T.surface n p hp) s K) (a : y ∈ neighbours K x)
    (c : Chord (T.surface n p hp) x y γ) : T.StraightEdge p x y γ := by
  apply c.regular (h.clear a)
  exact (h.trivalent.no_pair h.card a).imp (h.inner (neighbour_node (neighbour_symm a)))
    (h.inner (neighbour_node a))

theorem SmoothNet.edge (h : SmoothNet (T.surface n p hp) s K) (a : y ∈ neighbours K x) :
    ∃ γ, T.StraightEdge p x y γ ∧ Chord (T.surface n p hp) x y γ := by
  obtain ⟨γ,c⟩ := chord_exists _ (h.positive a) (h.straight a)
  exact ⟨γ,h.regular a c,c⟩

end Oct.Marked
