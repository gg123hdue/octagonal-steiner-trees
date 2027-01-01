import BridgeFibre
import BridgeLedger
/-! Clear minimum forces every label, including unmarked labels, to have degree at most one in the positive-edge quotient. -/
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

open Collapse

namespace Limit

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h


def bonds (i : M ⊕ J) := (h.fibres.src i,h.fibres.dst i)

theorem extract :
    Extract (A.oct p) ((Finset.univ.image home).image (asPoint A.faces)) h.bonds [] [] := by
  apply Extract.first
  have eq : h.bonds = Arbor.edge T lift := by
    funext i
    rw [bonds,h.src,h.dst]
    rfl
  rw [eq]
  exact h.least

omit [Finite W] in
theorem metric (x y : A.Pt) (ne : x ≠ y) : 0 < A.oct p x y :=
  ((A.polygon.travel _).nn _ _).lt_of_ne fun a => ne ((A.polygon.dist_zero h.pos _ _).mp a.symm)

theorem no_other (link : Joins h.bonds e x y) (pos : 0 < A.oct p x y)
    (i : W) (on : A.oct p x (A.atLabel i) + A.oct p (A.atLabel i) y = A.oct p x y) :
    (A.atLabel i = x ∧ ∀ f ≠ e, 0 < len f → ¬ inc x (h.bonds f)) ∨
    (A.atLabel i = y ∧ ∀ f ≠ e, 0 < len f → ¬ inc y (h.bonds f)) := by
  obtain ⟨R,best,keep,_⟩ := (h.extract.pick (by simp) link).finish
  have amount (f) : A.oct p (h.bonds f).1 (h.bonds f).2 = len f := h.arm_price f
  have no (f) (ne : f ≠ e) := keep f (by simp [ne])
  change Least _ _ ((x,y)::R) at best
  rcases best.label_cut pos h.metric h.clear (A.idx i) on with ⟨eq,q⟩|⟨eq,q⟩
  · exact .inl ⟨eq,fun f ne hp => q _ (no f ne) (by rwa [amount])⟩
  · exact .inr ⟨eq,fun f ne hp => q _ (no f ne) (by rwa [amount])⟩

def far (x : A.Pt) (e : h.fibres.Arm x) : A.Pt :=
  if h.fibres.src e.val=x then h.fibres.dst e.val else h.fibres.src e.val

theorem arm (e : h.fibres.Arm x) :
    Joins h.bonds e.val x (h.far x e) ∧ inc x (h.bonds e.val) ∧
      0 < len e.val ∧ A.oct p x (h.far x e) = len e.val := by
  rcases e.property with ⟨a,b⟩|⟨a,b⟩
  · have price : A.oct p x (h.far x e) = len e.val := by
      rw [far,ite_eq_left a]
      simpa only [a] using h.arm_price e.val
    exact ⟨.inl (by simp [bonds,far,a]),.inl a.symm,
      h.drawing.positive (e:=e.val) (fun he => b (he.symm.trans a)),price⟩
  · have price : A.oct p x (h.far x e) = len e.val := by
      rw [far,ite_eq_right b,A.oct_symm]
      simpa only [a] using h.arm_price e.val
    exact ⟨.inr (by simp [bonds,far,b,a]),.inr a.symm,
      h.drawing.positive (e:=e.val) (fun he => b (he.trans a)),price⟩

theorem degree (i : W) : Fintype.card (h.fibres.Arm (A.atLabel i)) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro a b
  obtain ⟨link,_,pos,price⟩ := h.arm a
  obtain ⟨_,hit,pb,_⟩ := h.arm b
  have positive := pos.trans_eq price.symm
  have diag : A.oct p (A.atLabel i) (A.atLabel i) = 0 := (A.polygon.travel _).refl _
  have on := h.no_other link positive i (by rw [diag,zero_add])
  rcases on with ⟨_,unique⟩|⟨bad,_⟩
  · apply Subtype.ext
    exact Classical.byContradiction fun ne => unique _ (Ne.symm ne) pb hit
  · rw [← bad,diag] at positive
    exact (lt_irrefl _ positive).elim

theorem leaves : h.fibres.Leaves := by
  intro m
  change Fintype.card (h.fibres.Arm (lift (leaf m))) ≤ 1
  rw [h.labels]
  exact h.degree (home m).val

theorem nonmark (hz : Nonempty (h.fibres.Centres x)) (i : W) : x ≠ A.atLabel i := by
  intro eq
  have d := h.leaves.degree hz
  rw [eq] at d
  have j := h.degree i
  omega

end Limit

end Oct.Bridge.Rooted
