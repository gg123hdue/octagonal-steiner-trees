import MotionSpace
import MarkedMinimum

/-! Convert any lift of the signed tree into a legitimate competitor for
the infimum over arbitrary intrinsic networks. No acyclicity or distinct
locations of the lifted junctions are required. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice
namespace Oct.Motion.Tree

variable {M J X : Type} (T : Tree M J)

abbrev Node (M J : Type) := Option (M ⊕ J)

def parent (e : M ⊕ J) : Node M J :=
  (T.outgoing.symm e).map (fun p => .inr p.1)

def nodePoint (t : ℝ) (l : M ⊕ J → ℝ) : Node M J → ℝ × ℝ
  | none => 0
  | some e => T.position t e l

theorem difference (t : ℝ) (l : M ⊕ J → ℝ) (e : M ⊕ J) :
    T.nodePoint t l (some e) - T.nodePoint t l (T.parent e) = T.diff t l e := by
  obtain ⟨k,rfl⟩ := T.outgoing.surjective e
  rcases k with _ | ⟨j,b⟩
  · simp [parent, nodePoint, T.first]
  · simp only [parent,Equiv.symm_apply_apply,Option.map_some,nodePoint]
    exact sub_eq_iff_eq_add'.mpr (T.next t l j b)

variable [Fintype M] [Fintype J]

def net (f : Node M J → X) :=
  (Finset.univ : Finset (M ⊕ J)).toList.map fun e => (f (T.parent e),f (some e))

theorem connected (f : Node M J → X) (x : Node M J) :
    Linked (T.net f) (f none) (f x) := by
  rcases x with _ | e
  · exact Linked.self _ _
  suffices ∀ k, ∀ e : M ⊕ J, T.depth e < k → Linked (T.net f) (f none) (f (some e))
    from this (T.depth e + 1) e (by omega)
  intro k
  induction k with
  | zero => intro e h; omega
  | succ k ih =>
    intro e he
    have last : Linked (T.net f) (f (T.parent e)) (f (some e)) :=
      linked_edge (List.mem_map.mpr ⟨e,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)
    refine Linked.trans ?_ last
    unfold parent
    cases h : T.outgoing.symm e with
    | none => exact Linked.self _ _
    | some p =>
      rcases p with ⟨j,b⟩
      exact ih (.inr j) (by have := T.parent_lt h; omega)

theorem net_weight (f : Node M J → X) (d : X → X → ℝ) :
    weight d (T.net f) = ∑ e, d (f (T.parent e)) (f (some e)) := by
  simp [weight,net,Function.comp_def]

theorem cost_le (f : Node M J → X) {d : X → X → ℝ} (hd : Travel d)
    (S : Finset X) (covered : ∀ x ∈ S, ∃ i, f i = x) (l : M ⊕ J → ℝ)
    (bound : ∀ e, d (f (T.parent e)) (f (some e)) ≤ l e) :
    steiner d S ≤ ∑ e, l e := by
  have connected' : Network S (T.net f) := by
    intro x hx y hy
    obtain ⟨i,rfl⟩ := covered _ hx
    obtain ⟨j,rfl⟩ := covered _ hy
    exact (T.connected f i).symm.trans (T.connected f j)
  apply (steiner_le hd connected').trans
  rw [T.net_weight]
  exact Finset.sum_le_sum (fun e _ => bound e)

end Oct.Motion.Tree
