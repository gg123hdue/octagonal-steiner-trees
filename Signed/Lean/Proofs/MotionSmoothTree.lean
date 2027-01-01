import MotionRegular
import MotionSmoothLeg
import BridgeFixed
import MarkedValidity

/-! Open-edge regularity is enough to keep the *same* signed tree in
the weak closed family. A lift is chosen once per node. The matching
of the smooth intrinsic distance to the chord is then simultaneous on
all incident arms. -/

set_option autoImplicit false
noncomputable section
open Oct.Lattice Oct.Marked Oct.Smooth Oct.Bridge.Rooted Filter
open scoped Topology
namespace Oct.Motion.Layout

def markMap (M K : Type) : Option M ↪ Labels M K := ⟨Sum.inl,Sum.inl_injective⟩

variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
  [DecidableEq M] [DecidableEq K]
  {z : Layout M J K} {T : Mesh (Labels M K)} (h : z.Regular T)

theorem Regular.lift_smooth_edges (n : ℕ) (hp : Positive T.faces (Mesh.placement z.p)) :
    ∀ᶠ w in 𝓝 z.centre, ∀ e X Y,
      T.Lift w.1 (h.site (z.T.parent e)) (z.target w (z.T.parent e)) X →
      T.Lift w.1 (h.site (some e)) (z.target w (some e)) Y →
      T.rho n w.1 X Y ≤ G n (z.T.diff w.2.2 w.2.1 e) := by
  refine eventually_all.mpr fun e => ?_
  obtain ⟨u,hu⟩ := h.straight e
  have q := T.lift_smooth_edge n z.p hp hu
  rw [h.centre_eq,h.centre_eq] at q
  have c : Continuous (fun w : State M J K =>
      (w.1,z.target w (z.T.parent e),z.target w (some e))) :=
    continuous_fst.prodMk (((z.T.node_cont _).comp continuous_snd).prodMk
      ((z.T.node_cont _).comp continuous_snd))
  filter_upwards [(c.tendsto z.centre).eventually q] with w hw X Y hx hy
  rw [← z.T.difference,Oct.Rounded.G_sub_comm]
  exact hw X Y hx hy

include h in
theorem Regular.lift_fixed (hp : Positive T.faces (Mesh.placement z.p)) :
    ∀ᶠ w in 𝓝 z.centre, z.matchesMarks w →
      ∃ Y, Oct.Bridge.Rooted.Fixed z.T T (markMap M K) w.1 w.2.2 w.2.1 Y := by
  filter_upwards [h.lift_sites hp,h.lift_smooth_edges 0 hp] with w sites edges k
  obtain ⟨Y,hy⟩ := sites k
  refine ⟨Y,(hy none).2.1 _ h.root,fun m => (hy _).2.1 _ (h.mark m),
    fun i => (hy i).2.2,fun e => le_antisymm (edges e _ _ (hy _) (hy _)) ?_⟩
  have low := T.rho_lower 0 w.1 (Y (z.T.parent e)) (Y (some e))
  rw [(hy _).2.2,(hy _).2.2,Oct.Rounded.G_sub_comm] at low
  unfold target at low
  rw [z.T.difference] at low
  exact low

include h in
theorem Regular.near_fixed (hp : Positive T.faces (Mesh.placement z.p))
    (one : ∑ e, z.l e = 1) (slack : ∀ i, sqLen (z.p i) < 4) :
    ∃ U ∈ 𝓝 (z.l,z.s), ∀ᶠ a in 𝓝 z.p, z.Feasible U a →
      ∃ s l Y, Frozen z.T T (markMap M K) a s l Y := by
  obtain ⟨V,hv,U,hu,lift⟩ := mem_nhds_prod_iff.mp (h.lift_fixed hp)
  have cap : ∀ᶠ a in 𝓝 z.p, ∀ i, sqLen (a i) < 4 := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun a : Labels M K → XY => sqLen (a i)) := by
      unfold sqLen
      fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (slack i)
  refine ⟨U,hu,?_⟩
  filter_upwards [T.positive_near z.p hp,eventually_mem_set.mpr hv,cap] with a pos ha small feasible
  obtain ⟨m,hm,e,l,u,c,base,leaves,_⟩ := feasible
  obtain ⟨Y,hY⟩ := lift (show (a,m) ∈ V ×ˢ U from ⟨ha,hm⟩) ⟨base,leaves⟩
  exact ⟨m.2,m.1,Y,hY,l,u,fun i => (e i).le,c.trans one,
    pos.valid T.polygon,fun i => (small i).le⟩

end Oct.Motion.Layout
