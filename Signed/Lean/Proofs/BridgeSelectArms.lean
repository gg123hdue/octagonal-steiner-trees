import BridgeInside
import BridgePatch
/-! Choose the incident arms by their intrinsic indices, preserving all untouched branches and zero self-loops. -/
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


theorem different (i j : h.fibres.Arm x) (ne : i ≠ j) : h.far x i ≠ h.far x j := by
  obtain ⟨a,_,pos,eq⟩ := h.arm i
  have b := (h.arm j).1
  intro same
  rw [← same] at b
  exact ne (Subtype.ext (h.extract.unique a b (pos.trans_eq eq.symm)))

theorem across_ne (i : h.fibres.Arm x) (j : h.fibres.Arm y)
    (xy : x ≠ y) (away : h.far x i ≠ y) : i.val ≠ j.val := by
  intro eq
  have hit := (h.arm j).2.1
  rw [← eq] at hit
  rcases (h.arm i).1 with r|r
  · rw [r] at hit
    exact hit.elim (fun e => xy e.symm) (fun e => away e.symm)
  · rw [r] at hit
    exact hit.elim (fun e => away e.symm) (fun e => xy e.symm)

omit [Finite W] in
theorem opposite {e : M ⊕ J} (xy : x ≠ y)
    (link : (h.fibres.src e=x ∧ h.fibres.dst e=y) ∨
      (h.fibres.dst e=x ∧ h.fibres.src e=y)) :
    ∃ (a : h.fibres.Arm x) (b : h.fibres.Arm y),
    a.val=e ∧ b.val=e ∧ h.far x a=y ∧ h.far y b=x ∧
      h.fibres.code y b = reverse (h.fibres.code x a) := by
  rcases link with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨⟨e,.inl ⟨a,fun eq => xy (eq.symm.trans b)⟩⟩,
      ⟨e,.inr ⟨b,fun eq => xy (a.symm.trans eq)⟩⟩,rfl,rfl,?_,?_,?_⟩ <;>
      simp [far,Fibres.code,reverse,a,b,xy]
  · refine ⟨⟨e,.inr ⟨a,fun eq => xy (eq.symm.trans b)⟩⟩,
      ⟨e,.inl ⟨b,fun eq => xy (a.symm.trans eq)⟩⟩,rfl,rfl,?_,?_,?_⟩ <;>
      simp [far,Fibres.code,reverse,a,b,Ne.symm xy]

theorem three (xy : x ≠ y) (a i : h.fibres.Arm x) (b j : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (ia : i ≠ a) (jb : j ≠ b) :
    Extract (A.oct p) ((Finset.univ.image home).image (asPoint A.faces)) h.bonds
      [i.val,a.val,j.val] [(x,h.far x i),(x,y),(y,h.far y j)] := by
  have ai : i.val ≠ a.val := fun eq => ia (Subtype.ext eq)
  have aj : a.val ≠ j.val := fun eq => jb (Subtype.ext (eq.symm.trans same))
  have ij := h.across_ne i j xy (by rw [← span];exact h.different i a ia)
  have top := (h.arm a).1
  rw [span] at top
  have first := h.extract.pick (by simp) (h.arm j).1
  have second := first.pick (by simp [aj]) top
  exact second.pick (by simp [ai,ij]) (h.arm i).1

theorem share (xy : x ≠ y) (a i : h.fibres.Arm x) (b j : h.fibres.Arm y)
    (same : a.val=b.val) (span : h.far x a=y)
    (ia : i ≠ a) (jb : j ≠ b) :
    Patch (A.oct p) x (h.far x i) (h.far y j) y y := by
  obtain ⟨R,k,_,_⟩ := (h.three xy a i b j same span ia jb).finish
  exact k.bridge

end Limit

end Oct.Bridge.Rooted
