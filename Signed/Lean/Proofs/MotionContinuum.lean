import MotionDrawing
import MotionTransport

/-! Stability of developments, intrinsic distances and straight parametrizations.
Convergence of the lifted points below is pointwise on the closed interval.
Positive gluing on the limiting disk recovers continuity of the limiting lift. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (U : Mesh V)
    {p : V → XY} {x y : U.Pt}

theorem coords_joint : Continuous (fun w : (V → XY) × U.Pt => U.coords w.1 w.2) := by
  change Continuous (fun w : (V → XY) × U.Pt =>
    ∑ i ∈ vertices U.faces, w.2.val i • w.1 i)
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)).smul
      ((continuous_apply i).comp continuous_fst)

variable {ι : Type*} {l : Filter ι} {q : ι → V → XY} {X Y : ι → U.Pt}

set_option maxHeartbeats 500000 in
theorem coords_limit (hq : Tendsto q l (𝓝 p)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => U.coords (q i) (X i)) l (𝓝 (U.coords p x)) := by
  have k := (U.coords_joint.tendsto (p,x)).comp (hq.prodMk_nhds hx)
  exact k

set_option maxHeartbeats 600000 in
theorem oct_limit [Fintype V] (hq : Tendsto q l (𝓝 p)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => U.oct (q i) (X i) (Y i)) l (𝓝 (U.oct p x y)) := by
  have base : Tendsto (fun i => U.oct p (X i) (Y i)) l (𝓝 (U.oct p x y)) :=
    ((U.polygon.continuous (placement p)).tendsto (x,y)).comp (hx.prodMk_nhds hy)
  have moving : Tendsto (fun i => placement (q i)) l (𝓝 (placement p)) :=
    ((continuous_pi (fun k => continuous_plane_mk.comp (continuous_apply k))).tendsto p).comp hq
  have err : Tendsto (fun i => 2 * (U.faces.card : ℝ) *
      dist (placement p) (placement (q i))) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.dist moving
      (a := placement p)) (a := 2 * (U.faces.card : ℝ))
  apply base.congr_dist
  refine squeeze_zero (fun i => dist_nonneg) ?_ err
  intro i
  rw [dist_comm, Real.dist_eq]
  exact U.polygon.perturb (p:=placement p) (p':=placement (q i))
    (fun k _ => dist_le_pi_dist _ _ k) (X i) (Y i)

theorem oct_tendsto (hp : Positive U.faces (placement p))
    (h : Tendsto (fun i => U.oct p x (X i)) l (𝓝 0)) : Tendsto X l (𝓝 x) := by
  refine tendsto_def.mpr ?_
  intro s hs
  obtain ⟨u,sub,op,hx⟩ := mem_nhds_iff.mp hs
  have cont : Continuous (U.oct p x) :=
    (U.polygon.continuous (placement p)).comp (continuous_const.prodMk continuous_id)
  have im := op.isClosed_compl.isCompact.image cont
  have out : (0:ℝ) ∈ (U.oct p x '' uᶜ)ᶜ := by
    rintro ⟨y,hy,eq⟩
    obtain rfl := (U.polygon.dist_zero hp x y).mp eq
    exact hy hx
  filter_upwards [h (im.isClosed.isOpen_compl.mem_nhds out)] with i hi
  exact sub (Classical.byContradiction fun hn => hi ⟨X i,hn,rfl⟩)

theorem line_cont (hp : Positive U.faces (placement p))
    {a b : XY} {u : ℝ → U.Pt}
    (line : ∀ s ∈ Set.Icc (0:ℝ) 1, U.coords p (u s) = mix s a b)
    (chord : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      U.oct p (u s) (u t) = N (U.coords p (u s) - U.coords p (u t))) :
    ContinuousOn u (Set.Icc (0:ℝ) 1) := by
  intro s hs
  apply U.oct_tendsto hp
  have c : Continuous (fun t : ℝ => N (mix s a b - mix t a b)) := by unfold N mix; fun_prop
  have h0 : N (mix s a b - mix s a b) = 0 := by simp [N]
  have k := c.tendsto s
  rw [h0] at k
  refine (k.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [chord _ hs _ ht,line s hs,line t ht]

end Oct.Motion.Mesh
