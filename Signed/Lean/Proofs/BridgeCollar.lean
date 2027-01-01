import BridgeSwing
import BridgeShift
/-! The local five-edge competitor is available in the actual abstract disk, with every off-patch incidence and both external sites fixed. -/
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
variable {A : Motion.Mesh W} {p : W → Site} {home : Option M ↪ Label A.faces}
variable {lift : Node M J → A.Pt} {O : Site} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

namespace Limit
open Collapse

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h


theorem far_at (i : h.fibres.Arm x) :
    along t (A.coords p x) (h.fibres.code x i) (len i.val) =
      A.coords p (h.far x i) := by
  rw [along,← h.radial]
  abel

theorem adjacent (xy : x ≠ y) (hx : Nonempty (h.fibres.Centres x))
    (hy : Nonempty (h.fibres.Centres y))
    (a : h.fibres.Arm x) (b : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (back : h.fibres.code y b = reverse (h.fibres.code x a)) :
    Neighbour t (h.fibres.starAt x) (h.fibres.starAt y) (h.fibres.code x a) := by
  refine ⟨A.coords p x,len a.val,(h.arm a).2.2.1,?_⟩
  rintro _ ⟨i,rfl⟩ p' _ ⟨j,rfl⟩ v z zj zb what
  have ia : i ≠ a := fun eq => p' (congrArg _ eq)
  have jb : j ≠ b := fun eq => v ((congrArg _ eq).trans back)
  have ready : Admits A p x y := by rw [← span]; exact h.toward hx a
  have left : Admits A p x (h.far x i) := h.toward hx i
  have right : Admits A p y (h.far y j) := h.toward hy j
  by_cases quad : Quad t (h.fibres.starAt y)
  · refine ⟨len i.val,len j.val,0,(h.arm i).2.2.1,(h.arm j).2.2.1,le_rfl,fun _ => rfl,?_⟩
    rw [h.far_at i,h.far_at a,span,h.far_at j,along,zero_smul,add_zero]
    exact Admits.fixed_pair (h.centre hx) (h.centre hy) ready left right
      (Admits.self (h.centre hy)) h.pos (h.share xy a i b j same span ia jb)
  · obtain ⟨k,rfl⟩ := what.resolve_right quad
    have kb : k ≠ b := fun eq => zb ((congrArg _ eq).trans back)
    have kj : k ≠ j := fun eq => zj (congrArg _ eq)
    have kind := (h.limits hy).resolve_right quad
    refine ⟨len i.val,len j.val,len k.val,(h.arm i).2.2.1,(h.arm j).2.2.1,
      h.nonneg _,fun q => (quad q).elim,?_⟩
    rw [h.far_at i,h.far_at a,span,h.far_at j,h.far_at k]
    exact Admits.fixed_pair (h.centre hx) (h.centre hy) ready left right
      (h.toward hy k) h.pos (h.four xy hy kind a i b j k same span ia jb kb kj)

theorem minimality : h.fibres.Minimal t := by
  refine ⟨h.leaves,fun _ hx => h.local_star hx,?_⟩
  intro x y xy hx hy e link
  obtain ⟨a,b,ea,eb,span,_,back⟩ := h.opposite xy link
  have near := h.adjacent xy hx hy a b (ea.trans eb.symm) span back
  rw [Fibres.code,ea] at near
  split at near <;> rename_i k
  · rw [ite_eq_left k]
    exact near
  · rw [ite_eq_right k]
    exact near

end Limit

end Oct.Bridge.Rooted
