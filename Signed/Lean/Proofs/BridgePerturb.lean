import BridgeRoute
import BridgePressure
import MotionSegment
import OctDiameter
/-! Independent repositioning of all labels and joints in one positive abstract disk. Only the original edges need to be regular. -/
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

structure Regular (T : Topology M J) (A : Motion.Mesh W) (p : W → V)
    (home : Option M ≃ Label A.faces) (lift : Node M J → A.Pt) (z : Node M J → V) : Prop where
  pos : Positive A.faces (dev p)
  labels : ∀ i, lift (leaf i) = asPoint A.faces (home i)
  interior : ∀ j, A.Interior (lift (joint j))
  placed : ∀ x, A.coords p (lift x) = z x
  straight : ∀ e, ∃ u, A.StraightEdge p (lift (T.parent e)) (lift (some e)) u

def displaced (A : Motion.Mesh W) (home : Option M ≃ Label A.faces)
    (w : Node M J → V) (i : W) := w (address home (A.idx i))

theorem displaced_cont (A : Motion.Mesh W) (home : Option M ≃ Label A.faces) :
    Continuous (displaced (J:=J) A home) :=
  continuous_pi fun i => continuous_apply (address (J:=J) home (A.idx i))

theorem displaced_mark (A : Motion.Mesh W) (home : Option M ≃ Label A.faces)
    (w : Node M J → V) (i : Label A.faces) :
    displaced A home w i.val = w (address home i) := rfl

namespace Regular

variable (h : Regular T A p home lift z)
include h

theorem aligned (i : Label A.faces) : lift (address home i) = asPoint A.faces i := by
  rw [address,h.labels,home.apply_symm_apply]

theorem centre : displaced A home z = p := by
  funext i
  rw [displaced,←h.placed,h.aligned]
  exact A.at_coords p i

theorem where_is (x : Node M J) : A.Interior (lift x) ∨ ∃ i, lift x=A.atLabel i := by
  rcases x with _|i|j
  · exact .inr ⟨(home none).val,h.labels none⟩
  · exact .inr ⟨(home (some i)).val,h.labels (some i)⟩
  · exact .inl (h.interior j)

theorem correct (w : Node M J → V) (x : Node M J) (i : W) (atLabel : lift x=A.atLabel i) :
    displaced A home w i = w x := by
  have at_leaf (k : Option M) (ak : lift (leaf k)=A.atLabel i) :
      displaced A home w i=w (leaf k) := by
    have hi : (home k).val=i := A.at_inj ((h.labels k).symm.trans ak)
    rw [←hi,displaced_mark,address,home.symm_apply_apply]
  rcases x with _|k|j
  · exact at_leaf none atLabel
  · exact at_leaf (some k) atLabel
  · exact ((h.interior j).1 i atLabel).elim

variable [Fintype M] [Fintype J]

theorem positions :
    ∀ᶠ w in 𝓝 z, ∃ Y : Node M J → A.Pt,
      ∀ i, A.Lift (displaced A home w) (lift i) (w i) (Y i) := by
  have one (i : Node M J) : ∀ᶠ w in 𝓝 z, ∃ y, A.Lift (displaced A home w) (lift i) (w i) y := by
    have cont : Continuous (fun w : Node M J → V => (displaced A home w,w i)) :=
      (displaced_cont A home).prodMk (continuous_apply i)
    have near := A.lift_node p h.pos (h.where_is i)
    rw [h.placed,←h.centre] at near
    filter_upwards [(cont.tendsto z).eventually near] with w hw
    exact hw (h.correct w i)
  filter_upwards [eventually_all.mpr one] with w hw
  choose Y hY using hw
  exact ⟨Y,hY⟩

theorem single_competitor (w : Node M J → V) (Y : Node M J → A.Pt)
    (hy : ∀ i, A.Lift (displaced A home w) (lift i) (w i) (Y i))
    (steps : ∀ e, A.oct (displaced A home w) (Y (T.parent e)) (Y (some e)) ≤
      N ((arms T).diff w e)) :
    cost A.faces Finset.univ (displaced A home w) ≤ (arms T).cost w := by
  refine T.cost_le Y (A.polygon.travel _) _ ?_ _ steps
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨address home i,(hy _).2.1 i.val (h.aligned i)⟩

variable [Fintype W]
theorem segments :
    ∀ᶠ w in 𝓝 z, ∀ e X Y,
      A.Lift (displaced A home w) (lift (T.parent e)) (w (T.parent e)) X →
      A.Lift (displaced A home w) (lift (some e)) (w (some e)) Y →
      A.oct (displaced A home w) X Y ≤ N ((arms T).diff w e) := by
  refine eventually_all.mpr fun e => ?_
  obtain ⟨u,hu⟩ := h.straight e
  have near := A.lift_edge p h.pos hu
  rw [h.placed,h.placed,←h.centre] at near
  have cont : Continuous (fun w : Node M J → V =>
      (displaced A home w,w (T.parent e),w (some e))) :=
    (displaced_cont A home).prodMk ((continuous_apply _).prodMk (continuous_apply _))
  filter_upwards [(cont.tendsto z).eventually near] with w hw X Y hx hy
  change _ ≤ N (w (some e)-w (T.parent e))
  rw [N_sub_comm]
  exact hw X Y hx hy

theorem compete : ∀ᶠ w in 𝓝 z,
    cost A.faces Finset.univ (displaced A home w) ≤ (arms T).cost w := by
  filter_upwards [h.positions,h.segments] with w sites edges
  obtain ⟨Y,hy⟩ := sites
  exact h.single_competitor w Y hy (fun e => edges e _ _ (hy _) (hy _))

end Regular

end Oct.Bridge.Rooted
