import BridgeForest
import BridgeSail
import BridgeMinimum
/-! A minimum regular tree has an embedding with piecewise-affine edges in the abstract disk. -/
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


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → V} {home : Option M ≃ Label A.faces}
variable {lift : Node M J → A.Pt} {z : Node M J → V}

variable [Fintype M] [Fintype J] [Finite W]
  {P : Pose T} {O : V}

namespace Regular

theorem embedding (h : Regular T A p home lift z)
    (minimal : (arms T).cost z ≤ cost A.faces Finset.univ p)
    (positive : ∀ i, 0 < N ((arms T).diff z i))
    {γ : M ⊕ J → ℝ → A.Pt}
    (straight : ∀ e, A.StraightEdge p (lift (T.parent e)) (lift (some e)) (γ e)) :
    Embedded T lift γ ∧ ∀ e, ∃ L, Split (γ e) 0 1 L := by
  have split := fun i => Trail.subdivision h.pos (straight i)
  have dist (i : M ⊕ J) :
      A.oct p (lift (T.parent i)) (lift (some i)) = N ((arms T).diff z i) := by
    obtain ⟨L,route⟩ := split i
    have k := straight i
    have eq := Trail.price k route le_rfl le_rfl
    rw [k.start,k.finish,h.placed,h.placed,sub_zero,one_mul,N_sub_comm] at eq
    exact eq
  have bound : weight (A.oct p) (T.net lift) ≤ cost A.faces Finset.univ p := by
    rw [T.net_weight]
    exact le_trans (Finset.sum_le_sum (fun i _ => (dist i).le)) minimal
  unfold cost markedS at bound
  have least := Least.mk (A.polygon.travel (dev p)) (K:=T.net lift) (by
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    rw [← h.aligned i,← h.aligned j]
    exact (T.connected lift _).symm.trans (T.connected lift _)) bound
  apply And.intro _ split
  apply Arbor.embedded least (fun i => (positive i).trans_eq (dist i).symm)
  intro i s hs
  obtain ⟨L,route⟩ := split i
  refine Trail.geodesic (straight i) route hs ?_
  rw [h.placed,h.placed,N_sub_comm]
  exact positive i

theorem pieces (h : Regular T A p home lift (P.world O))
    (minimal : (∑ i, P.len i) ≤ cost A.faces Finset.univ p) :
    ∃ γ : M ⊕ J → ℝ → A.Pt, Embedded T lift γ ∧
      (∀ e, A.StraightEdge p (lift (T.parent e)) (lift (some e)) (γ e)) ∧
      (∀ e, ∃ L, Split (γ e) 0 1 L) := by
  choose γ straight using h.straight
  have pair := h.embedding (by rw [P.original_cost];exact minimal)
    (fun i => by rw [P.measured];exact P.positive i) straight
  exact ⟨γ,pair.1,straight,pair.2⟩

end Regular

end Oct.Bridge.Rooted
