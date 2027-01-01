import OctLatticeEntry

/-!
A continuous initial segment gives a genuine incidence in the abstract polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Filter Topology

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {i : Label D} {w : ℝ × ℝ}

/-- Only an arbitrarily short initial part of the lifted segment is used.
Its starting vertex is identified in the abstract disk. -/
def InitialLift (D : Complex V) (p : V → Plane) (i : Label D) (w : ℝ × ℝ) : Prop :=
  ∃ γ : ℝ → Point D, Tendsto γ (𝓝[>] 0) (𝓝 (asPoint D i)) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (develop D p (γ t)).pt = (p i.val).pt + t • w

theorem InitialLift.starts (h : InitialLift D p i w) : Starts D p i w := by
  obtain ⟨γ,lim,path⟩ := h
  have c : Continuous (fun x : Point D => x.val i.val) :=
    (continuous_apply _).comp continuous_subtypeVal
  have ht := (c.tendsto (asPoint D i)).comp lim
  have hp : 0 < (asPoint D i).val i.val := by simp [asPoint,dirac]
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (γ t).val i.val :=
    ht.eventually (Ioi_mem_nhds hp)
  have tpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,he,hx,hy⟩ := (path.and (pos.and tpos)).exists
  obtain ⟨a,ha,hw⟩ := (γ t).property
  have hi : i.val ∈ a := by
    by_contra hn
    exact hx.ne' (hw.2.1 _ hn)
  exact ⟨⟨a,ha⟩,γ t,t,hi,hw,hy,by rw [he,add_sub_cancel_left]⟩

end
end Oct.Lattice
