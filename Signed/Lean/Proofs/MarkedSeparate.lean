import MarkedBill

/-! Geometric input at a normalized equality component. Distinct
terminal points and avoidance by fork nodes refer to the intrinsic
metric quotient. No box constraint is imposed. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Arbor

structure Separate {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
    (A : Tree M J) (T : Mesh V) (a : Option M ↪ V) (p : V → XY)
    (s : ℝ) (l : M ⊕ J → ℝ) (Y : Tree.Node M J → T.Pt) : Prop
    extends Fixed A T a p s l Y where
  lo : 0 ≤ s
  hi : s ≤ 1
  nonneg : ∀ e, 0 ≤ l e
  one : ∑ e, l e = 1
  valid : Valid T.faces (dev p)
  level : 1 ≤ alpha * plain T.faces (anchors T a) p
  marks : ∀ i j, i ≠ j → 0 < T.oct p (T.atLabel (a i)) (T.atLabel (a j))
  forks : ∀ j i, 0 < T.oct p (Y (some (.inr j))) (T.atLabel (a i))

end Oct.Marked
