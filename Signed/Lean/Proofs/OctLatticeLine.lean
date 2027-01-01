import OctLatticeRoute
import BridgeDisjoint

/-!
Control of a complete straight arm and of its face-by-face projected pieces.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted (Split)

namespace Developed

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    (U : Developed D p)

structure Straight (γ : ℝ → Point D) (v : Vec) : Prop where
  nz : v ≠ 0
  line : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
    U.dev (γ t) - U.dev (γ s) = (t-s) • v
  free : ∀ t ∈ Set.Ioo (0:ℝ) 1, FreePoint (γ t)

def portion (γ : ℝ → Point D) (a b : ℝ) := γ '' Set.Icc a b

namespace Straight
variable {U} {γ : ℝ → Point D} {v : Vec} (S : U.Straight γ v)
    {a b c : ℝ} {f : Face D}

include S in
theorem exact_time (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (e : γ a = γ b) : a = b := by
  have h := S.line a ha b hb
  rw [e,sub_self] at h
  by_contra ne
  exact (smul_ne_zero (sub_ne_zero.mpr (Ne.symm ne)) S.nz) h.symm

include S in
theorem cut (lo : 0 ≤ a) (hi : c ≤ 1) (x : Point D)
    (h : x ∈ portion γ a b) (k : x ∈ portion γ b c) : x = γ b := by
  obtain ⟨u,⟨l,m⟩,rfl⟩ := h
  obtain ⟨w,⟨p,q⟩,e⟩ := k
  have t := S.exact_time (a:=w) (b:=u) ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ e
  rw [show u=b by linarith]

include S in
theorem segment_cover (g : U.Lens) (lo : 0 ≤ a) (hi : b ≤ 1) (inc : a < b)
    (patch : ∀ t ∈ Set.Icc a b, γ t ∈ panel D f) {x : Vec}
    (m : x ∈ segment ℝ (U.output (γ a)) (U.output (γ b))) :
    ∃ y ∈ portion γ a b, U.output y = x := by
  rw [segment_eq_image'] at m
  obtain ⟨s,⟨hs,ks⟩,rfl⟩ := m
  let t := a+s*(b-a)
  have la : a ≤ t := le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr inc.le))
  have lb : t ≤ b := by unfold t; nlinarith
  refine ⟨_,⟨t,⟨la,lb⟩,rfl⟩,?_⟩
  have fa := patch a ⟨le_rfl,inc.le⟩
  have fb := patch b ⟨inc.le,le_rfl⟩
  have ft := patch t ⟨la,lb⟩
  have af := S.line a ⟨lo,inc.le.trans hi⟩
  have e := U.map_direction g fa fb (af b ⟨lo.trans inc.le,hi⟩)
  have h := U.map_direction g fa ft (af t ⟨lo.trans la,lb.trans hi⟩)
  rw [show t-a=s*(b-a) by unfold t;ring, mul_smul,← e] at h
  exact eq_add_of_sub_eq' h

end Straight
end Developed

end
end Oct.Lattice
