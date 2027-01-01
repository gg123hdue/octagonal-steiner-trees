import OctDirectStandard
import OctLatticeFixedCore
import OctSixInfo

/-! An injective developed drawing separates the intrinsic marks and
forks. The fixed-type barrier then forces the normalized six-site block. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Oct.Unfold
open Oct.Marked Oct.Motion Oct.Motion.PlaneLift Oct.Lattice Oct.Lattice.Assembly
open Oct.Arbor Oct.Bridge.Rooted Oct.Extremal Oct.FixedType Oct.FixedType.Barrier Finset
open scoped Classical
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {T : Mesh V} {a : Option M ↪ V} {p : V → XY} {R : Tree M J}
  {t : ℝ} {l : M ⊕ J → ℝ} {U : Tree.Node M J → T.Pt}

theorem separate (c : Carried R T.faces (T.idx ∘ a) p t l U)
    (inj : Function.Injective (R.nodePoint t l))
    (lo : 0 ≤ t) (hi : t ≤ 1) (nn : ∀ e, 0 ≤ l e) (one : ∑ e, l e = 1)
    (valid : Valid T.faces (dev p)) (lev : 1 ≤ alpha * plain T.faces (anchors T a) p) :
    Separate R T a p t l U := by
  have sep (i j : Tree.Node M J) (ne : i ≠ j) : 0 < T.oct p (U i) (U j) := by
    have diff : develop T.faces (dev p) (U i) ≠ develop T.faces (dev p) (U j) := by
      intro h
      exact ne (inj (by rw [← c.coords i,← c.coords j,h]))
    exact (dist_pos.mpr diff).trans_le (T.polygon.joined (dev p) _ _).chord
  refine ⟨c.to_fixed,lo,hi,nn,one,valid,lev,?_,?_⟩
  · intro i j ne
    have q := sep (leaf i) (leaf j) (by cases i <;> cases j <;> simp [leaf] at ne ⊢; assumption)
    rw [c.mark,c.mark] at q
    exact q
  · intro j i
    have q := sep (some (.inr j)) (leaf i) (by cases i <;> simp [leaf])
    rw [c.mark] at q
    exact q

theorem force [Fintype V] (z : Separate R T a p t l U) (many : 2 ≤ Fintype.card M) :
    Fintype.card M = 5 ∧ (t = 0 ∨ t = 1) ∧
    Rigid R (fun i => factor M • R.nodePoint t l i) := by
  have small : Fintype.card M ≤ 5 := by
    by_contra! big
    exact ban (by omega) (Oct.no_marked_collision _) z
  have r := six_info z many small
  refine ⟨r.size,r.pure,?_⟩
  have eq : (fun i => factor M • R.nodePoint t l i) = R.nodePoint t (factor M • l) :=
    funext fun i => (scaled_node R _ _ _ i).symm
  rw [eq]
  exact r.rigid

end Oct.Unfold

#print axioms Oct.Unfold.separate
#print axioms Oct.Unfold.force
