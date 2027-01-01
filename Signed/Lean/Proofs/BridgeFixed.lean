import BridgeRoot
import MotionScene
import OctCompact
import OctLatticeFace
/-! A finite-dimensional admission test for a fixed signed and coloured tree. In a singular disk the test is read in its intrinsic metric quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

/-- Rooted attachment, developed vertices and one strictly convex
chord equality per edge. No global injectivity of the development or
positivity of faces or edge lengths is assumed. -/
structure Fixed (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V)
    (p : V → XY) (s : ℝ) (l : M ⊕ J → ℝ) (lift : Node M J → T.Pt) : Prop where
  root : lift none = T.atLabel (a none)
  mark : ∀ m, lift (some (.inl m)) = T.atLabel (a (some m))
  coords : ∀ i, T.coords p (lift i) = A.nodePoint s l i
  chord : ∀ e, T.rho 0 p (lift (A.parent e)) (lift (some e)) = G 0 (A.diff s l e)

abbrev FixedState (M J : Type) (T : Motion.Mesh V) :=
  (V → XY) × (Motion.Tree.Parameters M J × (Node M J → T.Pt))

theorem Fixed.placed (h : Fixed A T a p s l lift) (i : Option M) :
    lift (leaf i) = T.atLabel (a i) := by
  cases i with
  | none => exact h.root
  | some m => exact h.mark m

theorem Fixed.origin (h : Fixed A T a p s l lift) : p (a none) = 0 := by
  have k := h.coords none
  rw [h.root,T.at_coords] at k
  exact k

theorem Fixed.diff (h : Fixed A T a p s l lift) (e : M ⊕ J) :
    T.coords p (lift (some e)) - T.coords p (lift (A.parent e)) = A.diff s l e := by
  rw [h.coords,h.coords,A.difference]

variable [Fintype M] [Fintype J]

/-- Closed weak diagrams. Normalization and the Euclidean cap are kept
separate from the geometric test so that changes of scale are permitted. -/
structure Frozen (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V)
    (p : V → XY) (s : ℝ) (l : M ⊕ J → ℝ) (lift : Node M J → T.Pt) : Prop
    extends Fixed A T a p s l lift where
  lo : 0 ≤ s
  hi : s ≤ 1
  nonneg : ∀ e, 0 ≤ l e
  one : (∑ e, l e) = 1
  valid : Valid T.faces (dev p)
  cap : ∀ i, sqLen (p i) ≤ 4

def states (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V) :
    Set (FixedState M J T) :=
  { w | Frozen A T a w.1 w.2.1.2 w.2.1.1 w.2.2 }

theorem mem_states {w : FixedState M J T} :
    w ∈ states A T a ↔ Frozen A T a w.1 w.2.1.2 w.2.1.1 w.2.2 := Iff.rfl

end Oct.Bridge.Rooted
