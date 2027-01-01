import MotionTiltClosure
import MotionTiltTransfer
import MotionTiltOn
import BridgeFixedCompletion
import BridgeSelectedLive

/-! A compact restriction in the *full* state space, with no need
for a condition on unselected lifts above the maximizing position. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (dev plain)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]

set_option maxHeartbeats 1500000 in
theorem completion_maximum_retile (A : Tree M J) {S : Set (Mesh (Labels M K))}
    (D : ∀ T : Mesh (Labels M K), Reward T) (d : ℝ)
    (many : 6 ≤ Fintype.card M) (ok : Compatible D)
    (ref : ∃ T ∈ S, ∃ w ∈ completion A T (chosen M K), Oct.alpha * price (base T w.1) (marked M K) = 1 ∧
      (D T).goal w.1 = d)
    (upper : ∀ T ∈ S, ∀ w ∈ completion A T (chosen M K), Oct.alpha * price (base T w.1) (marked M K) = 1 →
      (D T).goal w.1 ≤ d)
    (retile : ∀ T ∈ S, ∀ w ∈ completion A T (chosen M K),
      Oct.alpha * price (base T w.1) (marked M K) = 1 → (D T).goal w.1 = d →
      ∃ U ∈ S, FlipRun w.1 T.faces U.faces ∧ Positive U.faces (dev w.1))
    (good : ∀ T ∈ S, ∀ w ∈ completion A T (chosen M K), Oct.alpha * price (base T w.1) (marked M K) = 1 →
      (D T).goal w.1 = d → Positive T.faces (dev w.1) → (∀ i, sqLen (w.1 i) < 4) ∧
        (∀ j i, w.2.2 (joint j) ≠ w.2.2 (leaf i)))
    (support : ∀ T ∈ S, ∀ n (z : Layout M J K), z.T = A →
      Positive T.faces (dev z.p) → z.FixedBonus T n ((D T).smooth n)) :
    ∃ T ∈ S, ∃ w ∈ completion A T (chosen M K), Oct.alpha * price (base T w.1) (marked M K) = 1 ∧
      (D T).goal w.1 = d ∧ IsEmpty K ∧ (w.2.1.2 = 0 ∨ w.2.1.2 = 1) ∧
      ∃ (U : Mesh (Labels M K)) (Y : Tree.Node M J → U.Pt),
        Frozen A U (chosen M K) w.1 w.2.1.2 w.2.1.1 Y ∧
        Positive U.faces (dev w.1) ∧ base U w.1 = base T w.1 ∧
        UnitMesh U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • w.1)) ∧
        Positive U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • w.1)) := by
  have low : 2 ≤ Fintype.card M := by omega
  obtain ⟨B,hB,f,top⟩ := global_select A (chosen M K) (S:=S) D d
    (fun T => completion A T (chosen M K)) (fun T _ => completion_compact _ _ _)
    (fun _ _ => completion_states) ref upper
  obtain ⟨T,hT,run,hpos⟩ := retile B hB f.limit f.admissible f.exact_price.2 f.attained
  obtain ⟨g,eq,_⟩ := change_mesh (T:=B) (U:=T)
    (X:=fun E => completion A E (chosen M K)) (D:=D) (A:=A) (a:=chosen M K)
    f top hT (completion_compact A T (chosen M K)) completion_states ok
    (nearby_completion (T:=B) (U:=T) (w:=f.limit) (A:=A) (a:=chosen M K) run)
  have pos : Positive T.faces (dev g.limit.1) := by rw [eq]; exact hpos
  obtain ⟨slack,apart⟩ := good T hT _ g.admissible g.exact_price.2 g.attained pos
  have entry := completion_states g.admissible
  have fee : 1 ≤ Oct.alpha * plain T.faces (anchors T (chosen M K)) g.limit.1 := by
    rw [anchors,plain_eq]
    exact g.exact_price.2.ge
  have live := entry.selected_live pos fee many apart
  have nice : InteriorState A T (completion A T (chosen M K)) g.limit :=
    ⟨pos,live.full,live.inner,slack,(diagrams_around entry low fee live).mono
      (fun _ h y => diagrams_completion (h y))⟩
  obtain ⟨empty,pure,U,rank⟩ := g.ranked low completion_states nice
    (fun _ h live proper => proper.access (completion_states h) live) (support T hT)
  exact ⟨T,hT,g.limit,g.admissible,g.exact_price.2,g.attained,empty,pure,U,
    g.normalize low completion_states rank⟩

end Oct.Motion.Tilt
