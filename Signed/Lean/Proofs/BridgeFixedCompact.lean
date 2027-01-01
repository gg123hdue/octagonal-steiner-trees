import BridgeFixed
/-! Compactness at fixed topology, with moving lifted endpoints on disks that need not be positive. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

variable [Fintype V] {ι : Type*} {F : Filter ι}
  {q : ι → V → XY} {x y : T.Pt} {X Y : ι → T.Pt}

theorem fixed_rho_limit (j : ℕ) (hq : Tendsto q F (𝓝 p))
    (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y)) :
    Tendsto (fun i => T.rho j (q i) (X i) (Y i)) F (𝓝 (T.rho j p x y)) := by
  have c : Continuous (fun w : T.Pt × T.Pt => T.rho j p w.1 w.2) :=
    continuous_intrinsic closed_panel panel_cover (T.smooth_cont j p) (T.reaches j p)
  have base : Tendsto (fun i => T.rho j p (X i) (Y i)) F (𝓝 (T.rho j p x y)) :=
    (c.tendsto (x,y)).comp (hx.prodMk_nhds hy)
  have err : Tendsto (fun i => 2 * (Fintype.card (Face T.faces) : ℝ) *
      (kappa j * (2 * dist p (q i)))) F (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul ((tendsto_const_nhds.dist hq (a:=p)).const_mul 2)
        (a := kappa j)) (a := 2 * (Fintype.card (Face T.faces) : ℝ))
  apply base.congr_dist
  refine squeeze_zero (fun i => dist_nonneg) ?_ err
  intro i
  rw [dist_comm, Real.dist_eq]
  exact T.perturb j p (q i) _ _ (Extremal.dev_le p (q i))

variable [Fintype M] [Fintype J]
  {w : FixedState M J T} {z : ι → FixedState M J T}

theorem states_limit [F.NeBot] (h : Tendsto z F (𝓝 w))
    (ok : ∀ᶠ i in F, z i ∈ states A T a) : w ∈ states A T a := by
  have hp := h.fst_nhds
  have hn := h.snd_nhds.fst_nhds
  have hl := hn.fst_nhds
  have hs := hn.snd_nhds
  have atNode (v : Node M J) := tendsto_pi_nhds.mp h.snd_nhds.snd_nhds v
  have cp (v : Node M J) := T.coords_limit hp (atNode v)
  have loc (v : Node M J) : T.coords w.1 (w.2.2 v) = A.nodePoint w.2.1.2 w.2.1.1 v :=
    tendsto_nhds_unique ((cp v).congr' (ok.mono fun _ e => e.coords v))
      (((A.node_cont v).tendsto w.2.1).comp hn)
  refine ⟨⟨?_,?_,loc,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · exact tendsto_nhds_unique ((atNode _).congr' (ok.mono fun _ e => e.root)) tendsto_const_nhds
  · intro m
    exact tendsto_nhds_unique ((atNode _).congr' (ok.mono fun _ e => e.mark m)) tendsto_const_nhds
  · intro e
    have chord := fixed_rho_limit 0 hp (atNode (A.parent e)) (atNode (some e))
    have d := ((Motion.G_cont 0).tendsto _).comp ((cp (some e)).sub (cp (A.parent e)))
    suffices eq : T.rho 0 w.1 (w.2.2 (A.parent e)) (w.2.2 (some e)) =
        G 0 (T.coords w.1 (w.2.2 (some e)) - T.coords w.1 (w.2.2 (A.parent e))) by
      rw [eq,loc,loc,A.difference]
    exact tendsto_nhds_unique (chord.congr' (ok.mono fun _ f =>
      (f.chord e).trans (congrArg (G 0) (f.diff e).symm))) d
  · exact ge_of_tendsto hs (ok.mono fun _ e => e.lo)
  · exact le_of_tendsto hs (ok.mono fun _ e => e.hi)
  · exact fun e => ge_of_tendsto (tendsto_pi_nhds.mp hl e) (ok.mono fun _ f => f.nonneg e)
  · have c : Continuous (fun x : M ⊕ J → ℝ => ∑ e, x e) :=
      continuous_finsetSum _ (fun e _ => continuous_apply e)
    exact tendsto_nhds_unique (((c.tendsto _).comp hl).congr' (ok.mono fun _ f => f.one))
      tendsto_const_nhds
  · exact (Extremal.valid_closed T.faces).mem_of_tendsto hp (ok.mono fun _ f => f.valid)
  · intro i
    have c : Continuous sqLen := by unfold sqLen; fun_prop
    exact le_of_tendsto ((c.tendsto _).comp (tendsto_pi_nhds.mp hp i)) (ok.mono fun _ f => f.cap i)

theorem states_closed (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V) :
    IsClosed (states A T a) := by
  apply closure_subset_iff_isClosed.mp
  intro w hw
  have : (𝓝[states A T a] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
  exact states_limit (F:=𝓝[states A T a] w) (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin

theorem Frozen.box (h : Frozen A T a p s l lift) : ‖p‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
  intro i
  have k := h.cap i
  unfold sqLen at k
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
  constructor <;> constructor <;>
    nlinarith [sq_nonneg (p i).1,sq_nonneg (p i).2]

theorem states_compact (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V) :
    IsCompact (states A T a) := by
  have k : IsCompact ((Metric.closedBall (0 : V → XY) 2) ×ˢ
      ((Set.Icc (0 : M ⊕ J → ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) ×ˢ
      (Set.univ : Set (Node M J → T.Pt)))) :=
    (isCompact_closedBall _ _).prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ)
  apply k.of_isClosed_subset (states_closed _ _ _)
  intro w h
  refine ⟨?_,⟨⟨h.nonneg,?_⟩,h.lo,h.hi⟩,Set.mem_univ _⟩
  · simpa [Metric.mem_closedBall] using h.box
  · intro e
    exact (Finset.single_le_sum (f:=w.2.1.1) (fun j _ => h.nonneg j)
      (Finset.mem_univ e)).trans_eq h.one

end Oct.Bridge.Rooted
