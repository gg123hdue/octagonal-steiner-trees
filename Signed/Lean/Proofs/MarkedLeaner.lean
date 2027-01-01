import BridgeFixedLive

/-! Target of fixed-type equality descent. The same tree, scalar
parameter, edge lengths and terminal positions are retained. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Arbor

def Leaner {M J V : Type} [Fintype M] [Fintype J] [DecidableEq V] [Fintype V]
    (A : Tree M J) (T : Mesh V) (a : Option M ↪ V) (p : V → XY)
    (s : ℝ) (l : M ⊕ J → ℝ) : Prop :=
  ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
    (b : Option M ↪ W) (q : W → XY) (Z : Tree.Node M J → U.Pt),
    Fintype.card W < Fintype.card V ∧ Frozen A U b q s l Z ∧
    (∀ i, q (b i) = p (a i)) ∧ 1 ≤ alpha * plain U.faces (anchors U b) q ∧
    (∀ i j, T.oct p (T.atLabel (a i)) (T.atLabel (a j)) ≤
      U.oct q (U.atLabel (b i)) (U.atLabel (b j))) ∧
    ∀ i j, MST.bottle (labelDist T.faces (dev p)) (T.idx (a i)) (T.idx (a j)) ≤
      MST.bottle (labelDist U.faces (dev q)) (U.idx (b i)) (U.idx (b j))

end Oct.Marked
