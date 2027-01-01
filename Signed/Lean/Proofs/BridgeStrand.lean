import BridgeLimit
import MotionDrawing
import MotionTransport
/-! The input interface accepts variable triangulations, unmarked labels and zero arms, and measures every subarc exactly. -/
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

theorem Limit.of_drawing [Fintype M] [Fintype J]
    (D : T.Drawing A home p O t len)
    (pos : Positive A.faces (dev p)) (lo : 0 ≤ t) (hi : t ≤ 1)
    (nonneg : ∀ e, 0 ≤ len e)
    (minimal : (∑ e, len e) ≤ cost A.faces (Finset.univ.image home) p)
    (clear : Extremal.Clear A.faces (Finset.univ.image home) p) :
    Limit T A p home D.lift O t len := by
  refine ⟨pos,lo,hi,nonneg,?_,D.developed,?_,minimal,clear⟩
  · intro i
    have k := D.mark i
    cases i <;> exact k
  · intro e
    obtain ⟨γ,l,r,c,h⟩ := D.straight e
    exact ⟨γ,l,r,c,h⟩

namespace Strand
open Motion (mix)
def restrict (u : ℝ → A.Pt) (a b s : ℝ) := u ((1-s)*a+s*b)
theorem sub (h : Strand A p x y u) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : Strand A p (u a) (u b) (restrict u a b) := by
  let v (s : ℝ) := (1-s)*a+s*b
  have good : Set.MapsTo v (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1) := by
    intro s hs
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) ha.1) (mul_nonneg hs.1 hb.1),
      (add_le_add (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hs.2))
        (mul_le_mul_of_nonneg_left hb.2 hs.1)).trans_eq (by ring)⟩
  have cv : Continuous v := by unfold v;fun_prop
  refine ⟨by simp [restrict],by simp [restrict],h.cont.comp cv.continuousOn good,?_⟩
  intro s hs
  change A.coords p (u (v s)) = _
  rw [h.line _ (good hs),h.line a ha,h.line b hb]
  unfold mix v
  module

theorem reverse (h : Strand A p x y u) :
    Strand A p y x (restrict u 1 0) := by
  simpa only [h.start,h.finish] using h.sub (a:=1) (b:=0)
    ⟨zero_le_one,le_rfl⟩ ⟨le_rfl,zero_le_one⟩

variable [Finite W]

theorem exact_cost (h : Strand A p x y u) :
    A.oct p x y = N (A.coords p x - A.coords p y) := by
  have m := A.continuous_segment p _ Motion.oct_segments h.cont h.line
  rw [h.start,h.finish] at m
  exact le_antisymm m ((A.polygon.joined _ _ _).chord)

theorem chord (h : Strand A p x y u) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (ab : a ≤ b) :
    A.oct p (u a) (u b) = (b-a) * A.oct p x y := by
  rw [(h.sub ha hb).exact_cost,h.line _ ha,h.line _ hb,h.exact_cost]
  exact Motion.Mesh.mix_norm (p,A.coords p x,A.coords p y) ab

theorem left (h : Strand A p x y u) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    A.oct p x (u a) = a * A.oct p x y := by
  simpa only [h.start,sub_zero] using h.chord ⟨le_rfl,zero_le_one⟩ ha ha.1

theorem right (h : Strand A p x y u) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    A.oct p (u a) y = (1-a) * A.oct p x y := by
  simpa only [h.finish] using h.chord ha ⟨zero_le_one,le_rfl⟩ ha.2

end Strand

end Oct.Bridge.Rooted
