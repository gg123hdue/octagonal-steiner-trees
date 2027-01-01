import BridgeClear
/-! Short radial pieces of two distinct arms cannot be reconnected more cheaply. -/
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

namespace Least
theorem two_chords {X : Type} {d : X → X → ℝ} {S : Finset X}
    {K : List (X × X)} {o a b x y : X}
    (g : Least d S ((o,a)::(o,b)::K))
    (first : d o x + d x a = d o a) (second : d o y + d y b = d o b) :
    d o x ≤ d x y := by
  let L := (x,y)::(x,a)::(o,y)::(y,b)::K
  have net : Network S L := by
    intro u hu v hv P h
    apply g.covers u hu v hv P
    have xy : P x ↔ P y := h (x,y) (by simp [L])
    have xa : P x ↔ P a := h (x,a) (by simp [L])
    have oy : P o ↔ P y := h (o,y) (by simp [L])
    have yb : P y ↔ P b := h (y,b) (by simp [L])
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact oy.trans (xy.symm.trans xa)
    rcases List.mem_cons.mp he with rfl|he
    · exact oy.trans yb
    · exact h _ (by simp [L,he])
  have e := g.minimum.trans (steiner_le g.travel net)
  simp only [L,weight_cons] at e
  linarith

end Least

namespace Limit

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h

theorem radial (e : h.fibres.Arm x) :
    A.coords p (h.far x e) - A.coords p x =
      len e.val • axis t (h.fibres.code x e) := by
  have q := h.drawing.directed e.val
  change A.coords p (h.fibres.dst e.val) - A.coords p (h.fibres.src e.val) =
    len e.val • axis t (h.fibres.forward e.val,h.fibres.T.colour e.val) at q
  rcases e.property with ⟨a,b⟩|⟨a,b⟩
  · rw [far,ite_eq_left a,Fibres.code,ite_eq_left a]
    rwa [a] at q
  · rw [far,ite_eq_right b,Fibres.code,ite_eq_right b,← neg_sub]
    rw [a] at q
    rw [q,axis,axis,signed_flip,smul_neg]

omit [Finite W] in
theorem arc (e : h.fibres.Arm x) : ∃ u, Strand A p x (h.far x e) u := by
  obtain ⟨u,g⟩ := h.arm_path e.val
  rcases e.property with ⟨a,b⟩|⟨a,b⟩
  · rw [far,ite_eq_left a]
    rw [a] at g
    exact ⟨u,g⟩
  · rw [far,ite_eq_right b]
    rw [a] at g
    exact ⟨_,g.reverse⟩

theorem reach (e : h.fibres.Arm x) {U : Set A.Pt} (near : U ∈ 𝓝 x) :
    ∃ l : ℝ, 0 < l ∧ ∀ a, 0 ≤ a → a ≤ l →
      ∃ v ∈ U, A.coords p v = A.coords p x + a • axis t (h.fibres.code x e) ∧
        A.oct p x v = a ∧ A.oct p x v + A.oct p v (h.far x e) = A.oct p x (h.far x e) := by
  obtain ⟨_,_,pos,price⟩ := h.arm e
  obtain ⟨u,g⟩ := h.arc e
  have cont := g.cont 0 ⟨le_rfl,zero_le_one⟩
  have ne : U ∈ 𝓝 (u 0) := by rwa [g.start]
  have inc := eventually_nhdsWithin_iff.mp (cont.eventually (show ∀ᶠ z in 𝓝 (u 0), z ∈ U from ne))
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp inc
  let k := min (δ/2) 1
  refine ⟨k*len e.val,mul_pos (lt_min (half_pos hδ) zero_lt_one) pos,?_⟩
  intro a lo hi
  let r := a/len e.val
  have up : r ≤ k := (div_le_iff₀ pos).mpr hi
  have rr : r ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg lo pos.le,up.trans (min_le_right _ _)⟩
  have small : dist r 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg rr.1]
    exact (up.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have step : r * len e.val = a := div_mul_cancel₀ _ pos.ne'
  refine ⟨u r,good small rr,?_,?_,?_⟩
  · rw [g.line r rr,Motion.mix,← step,←smul_smul,← h.radial]
    module
  · rw [g.left rr,price,step]
  · rw [g.left rr,g.right rr];ring

end Limit

end Oct.Bridge.Rooted
