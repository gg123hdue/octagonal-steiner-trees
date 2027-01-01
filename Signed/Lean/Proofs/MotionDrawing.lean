import MotionRegular

/-! Directed drawings allowing collapsed edges in an arbitrary triangulated disk.
The lift is part of the data. Labels are attached to the abstract disk even
when their developments in the plane coincide. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice
namespace Oct.Motion

namespace Tree
variable {M J W : Type} [DecidableEq W]

structure Drawing (T : Tree M J) (A : Mesh W) (home : Option M ↪ Label A.faces)
    (p : W → XY) (O : XY) (t : ℝ) (len : M ⊕ J → ℝ) where
  lift : Node M J → A.Pt
  mark : ∀ i : Option M, lift (i.map Sum.inl) = asPoint A.faces (home i)
  developed : ∀ i, A.coords p (lift i) = O + T.nodePoint t len i
  straight : ∀ e, ∃ u : ℝ → A.Pt, u 0 = lift (T.parent e) ∧ u 1 = lift (some e) ∧
    ContinuousOn u (Set.Icc (0:ℝ) 1) ∧ ∀ s ∈ Set.Icc (0:ℝ) 1,
      A.coords p (u s) = mix s (A.coords p (lift (T.parent e))) (A.coords p (lift (some e)))

end Tree

namespace Layout
variable {M K : Type} [DecidableEq M] [DecidableEq K] [IsEmpty K]
  (U : Mesh (Labels M K))

def allLabels : Option M ≃ Label U.faces where
  toFun i := U.idx (.inl i)
  invFun a := Sum.elim id isEmptyElim a.val
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨a|b,h⟩
    · rfl
    exact (IsEmpty.false b).elim

theorem allLabels_at (i : Option M) :
    asPoint U.faces (allLabels U i) = U.atLabel (.inl i) := rfl

end Layout
end Oct.Motion
