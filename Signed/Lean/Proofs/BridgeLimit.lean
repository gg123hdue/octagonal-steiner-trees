import BridgeRoot
import MotionSegment
import OctDescent
/-! Weak limits, allowing collapsed edges and unreduced auxiliary labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)


abbrev Site := ℝ × ℝ

variable {M J W : Type} [DecidableEq W]

structure Strand (A : Motion.Mesh W) (p : W → Site) (x y : A.Pt) (γ : ℝ → A.Pt) : Prop where
  start : γ 0 = x
  finish : γ 1 = y
  cont : ContinuousOn γ (Set.Icc (0:ℝ) 1)
  line : ∀ s ∈ Set.Icc (0:ℝ) 1, A.coords p (γ s) =
    Motion.mix s (A.coords p x) (A.coords p y)

variable [Fintype M] [Fintype J]

structure Limit (T : Topology M J) (A : Motion.Mesh W) (p : W → Site)
    (home : Option M ↪ Label A.faces) (lift : Node M J → A.Pt)
    (O : Site) (t : ℝ) (len : M ⊕ J → ℝ) : Prop where
  pos : Positive A.faces (dev p)
  lo : 0 ≤ t
  hi : t ≤ 1
  nonneg : ∀ e, 0 ≤ len e
  labels : ∀ i, lift (leaf i) = asPoint A.faces (home i)
  placed : ∀ i, A.coords p (lift i) = O + T.nodePoint t len i
  strands : ∀ e, ∃ γ, Strand A p (lift (T.parent e)) (lift (some e)) γ
  minimal : (∑ e, len e) ≤ cost A.faces (Finset.univ.image home) p
  clear : Extremal.Clear A.faces (Finset.univ.image home) p

end Oct.Bridge.Rooted
