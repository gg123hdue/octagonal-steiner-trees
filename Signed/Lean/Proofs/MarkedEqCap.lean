import MarkedFanTrim
import MarkedReindex

/-! The box constraints are slack at a least-cardinality equality
choice. In fact every label belongs to the closed octagonal unit ball. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Margin Oct.Lattice Oct.Arbor
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ}
  {T : Mesh V} {a : Option M ↪ V} {Y : Tree.Node M J → T.Pt}

theorem frozen_mark_bound (d : Frozen A T a p t l Y) (i : Option M) : N (p (a i)) ≤ 1 := by
  have head := Linked.length_bound (T.polygon.travel (dev p)) (A.connected Y (leaf i)).symm
  have reach : pathDist T.faces (dev p) (Y (leaf i)) (Y none) ≤ 1 := head.trans_eq d.bill
  rw [d.toFixed.placed,d.root] at reach
  have w := (T.polygon.label_chord (dev p) (T.idx (a i)) (T.idx (a none))).trans reach
  change N (p (a i) - p (a none)) ≤ 1 at w
  rwa [d.toFixed.origin,sub_zero] at w

theorem frozen_box [Finite V] (d : Frozen A T a p t l Y)
    (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M))
    (high : 1 ≤ alpha * plain T.faces (anchors T a) p) (pos : Positive T.faces (dev p))
    (no : ¬ Reduced A T.faces (T.idx ∘ a) p t l) (i : V) : N (p i) ≤ 1 := by
  obtain ⟨u,bound,eq⟩ := norming (p i)
  rw [←eq]
  by_cases zero : u=0
  · simp [zero,Oct.Lattice.dot]
  obtain ⟨q,_,sector,top⟩ := sector_max (dev p) ⟨i,T.full i⟩ zero
  have marked : ∃ j, a j = q := by
    by_contra! free
    exact no ((frozen_earned d high).delete_fan many gap pos sector free)
  obtain ⟨j,rfl⟩ := marked
  exact (top i (T.full i)).trans ((bound _).trans (frozen_mark_bound d j))

theorem frozen_slack [Finite V] (d : Frozen A T a p t l Y)
    (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M))
    (high : 1 ≤ alpha * plain T.faces (anchors T a) p) (pos : Positive T.faces (dev p))
    (no : ¬ Reduced A T.faces (T.idx ∘ a) p t l) (i : V) : sqLen (p i) < 4 := by
  have le := frozen_box d many gap high pos no i
  exact (N_sq_bounds _).1.trans_lt (by nlinarith [N_nonneg (p i)])

end Oct.Marked
