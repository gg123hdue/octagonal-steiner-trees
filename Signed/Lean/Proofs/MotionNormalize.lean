import MotionScale
import MotionEquilateral
import OctLatticeOrient
import OctLimit

/-! Passing from smooth equilateral cells to a positive octagonal unit mesh.
Local positivity need not be closed on arbitrary developments. Here every
limiting face has three sides of equal positive length, so none can flatten. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (U : Mesh V)
    {ι : Type*} {l : Filter ι} [l.NeBot] {p : V → XY} {q : ι → V → XY}

theorem positive_limit (hq : Tendsto q l (𝓝 p))
    (pos : ∀ᶠ i in l, Positive U.faces (placement (q i)))
    (nf : ∀ (f : Face U.faces) (a b c : V), U.Triangle f a b c →
      area (p a) (p b) (p c) ≠ 0) : Positive U.faces (placement p) := by
  intro f g adj x hx y hy eq
  by_cases same : f = g
  · subst g
    obtain ⟨a,b,c,h⟩ := U.any_triangle f
    exact U.tri_injective p h (nf f _ _ _ h) hx hy (congrArg Plane.pt eq)
  obtain ⟨e,he,u,v⟩ := adj.resolve_left (fun eq => same (Subtype.ext eq))
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp he
  obtain ⟨c,s⟩ := U.complete_triangle ne (u (by simp)) (u (by simp))
  obtain ⟨d,t⟩ := U.complete_triangle ne (v (by simp)) (v (by simp))
  have cont (k : V) : Continuous (fun z : V → XY => area (z a) (z b) (z k)) :=
    area_cont (continuous_apply _) (continuous_apply _) (continuous_apply _)
  have sign : area (p a) (p b) (p c) * area (p a) (p b) (p d) ≤ 0 := by
    apply le_of_tendsto ((((cont c).mul (cont d)).tendsto p).comp hq)
    exact pos.mono fun i hp => (U.area_sign _ hp same s t).le
  exact U.cross_inj p s t
    (lt_of_le_of_ne sign (mul_ne_zero (nf _ _ _ _ s) (nf _ _ _ _ t)))
    x hx y hy (congrArg Plane.pt eq)

variable {j : ι → ℕ} {r : ι → ℝ} {L : ℝ}

theorem cells_limit (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p))
    (hr : Tendsto r l (𝓝 L))
    (cells : ∀ᶠ i in l, U.Equilateral (j i) (q i) (r i)) :
    ∀ a b, a ≠ b → U.shares a b → N (p a - p b) = L := by
  intro a b ne e
  have h := Oct.Select.smooth_limit hj
    ((tendsto_pi_nhds.mp hq a).sub (tendsto_pi_nhds.mp hq b))
  exact tendsto_nhds_unique (h.congr' (cells.mono fun i hi => hi a b ne e)) hr

theorem unit_limit (hj : Tendsto j l atTop) (hq : Tendsto q l (𝓝 p))
    (hr : Tendsto r l (𝓝 L)) (Lpos : 0 < L)
    (cells : ∀ᶠ i in l, U.Equilateral (j i) (q i) (r i))
    (pos : ∀ᶠ i in l, Positive U.faces (placement (q i))) :
    Positive U.faces (placement p) ∧ UnitMesh U.faces (placement (L⁻¹ • p)) ∧
      Positive U.faces (placement (L⁻¹ • p)) := by
  have edges := U.cells_limit hj hq hr cells
  have unit : UnitMesh U.faces (placement (L⁻¹ • p)) := by
    refine ⟨U.polygon.card,?_⟩
    rintro a b ⟨ne,f,hf,ha,hb⟩
    change N (L⁻¹ • p a - L⁻¹ • p b) = 1
    rw [← smul_sub,N_smul,abs_of_pos (inv_pos.mpr Lpos),
      edges _ _ ne ⟨⟨f,hf⟩,ha,hb⟩,inv_mul_cancel₀ Lpos.ne']
  have scaled : Positive U.faces (placement (L⁻¹ • p)) := by
    apply U.positive_limit ((tendsto_const_nhds : Tendsto (fun _ : ι => L⁻¹) l (𝓝 L⁻¹)).smul hq)
      (pos.mono fun i hp => U.positive_scale hp (inv_ne_zero Lpos.ne'))
    intro f a b c h
    have mem : ({a,b,c}:Finset V) ∈ U.faces := h.eq ▸ f.property
    exact (unit.tri mem).det_ne
  exact ⟨by simpa only [smul_inv_smul₀ Lpos.ne'] using U.positive_scale scaled Lpos.ne',
    unit,scaled⟩

end Oct.Motion.Mesh
