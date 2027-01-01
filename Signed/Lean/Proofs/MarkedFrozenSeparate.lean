import MarkedPaid
import MarkedInitial

/-! Positive tips suffice for preservation of all terminal and
branch separations under changes of the ambient diagram. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Arbor
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Tree.Node M J → T.Pt}

theorem Separate.uncapped (h : Separate A T a p s l Y) : Uncapped A T a p s l := by
  have e := h.level
  rw [←home_eq] at e
  exact ⟨h.valid,⟨⟨_,Carried.of_fixed h.toFixed⟩,h.lo,h.hi,h.nonneg,h.one,e⟩⟩

theorem Uncapped.separate (w : Uncapped A T a p s l)
    (h : Fixed A T a p s l Y) (tips : Tips A l) : Separate A T a p s l Y := by
  have g : Safe T.faces p := Piece.safe (.inl ⟨T.polygon,w.valid⟩)
  have away := w.data.tip_away g (Carried.of_fixed h) tips
  refine ⟨h,w.data.lo,w.data.hi,w.data.nonneg,w.data.one,w.valid,w.level,?_,?_⟩
  · intro i j ne
    have u := away i (leaf j) (leaf_injective.ne ne.symm)
    rw [h.placed] at u
    exact u
  · intro j i
    exact (away i (joint j) (label_is_not_joint i j).symm).trans_eq (g.solid.travel.sym _ _)

theorem frozen_separate (f : Frozen A T a p s l Y)
    (high : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (tips : Tips A l) : Separate A T a p s l Y :=
  Uncapped.separate ⟨f.valid,frozen_earned f high⟩ f.toFixed tips

end Oct.Marked
