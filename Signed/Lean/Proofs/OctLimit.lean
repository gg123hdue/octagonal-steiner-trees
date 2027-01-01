import OctSmoothStar
/-! Limits for supports on normalized directions with vanishing lengths. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Pressure Oct.Smooth Filter Topology

theorem n_cont : Continuous Lattice.N := by unfold Lattice.N; fun_prop

theorem dot_cont : Continuous (fun a : Vec × Vec => dot a.1 a.2) := by
  unfold dot; fun_prop

variable {α : Type*} {l : Filter α} [l.NeBot] {n : α → ℕ}
  {x y z f g h : α → Vec} {X Y Z F G' H : Vec}

omit [l.NeBot] in
theorem smooth_limit (hn : Tendsto n l atTop) (hx : Tendsto x l (𝓝 X)) :
    Tendsto (fun i => G (n i) (x i)) l (𝓝 (Lattice.N X)) := by
  have a := (n_cont.tendsto X).comp hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le a _
    (fun i => N_le_G (n i) (x i)) (fun i => G_le (n i) (x i))
  simpa only [one_mul,Function.comp_apply] using (kappa_one.comp hn).mul a

theorem SUnit.limits (hn : Tendsto n l atTop)
    (hx : Tendsto x l (𝓝 X)) (hf : Tendsto f l (𝓝 F))
    (hu : ∀ i, SUnit (n i) (x i) (f i)) : Unit X F := by
  have en := smooth_limit hn hx
  have ev := (dot_cont.tendsto (F,X)).comp (hf.prodMk_nhds hx)
  refine ⟨?_,?_,?_⟩
  · exact tendsto_nhds_unique en (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hu i).unit.symm))
  · intro u
    have hd := (dot_cont.tendsto (F,u)).comp (hf.prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hd ((G_limit u).comp hn)
      (Eventually.of_forall fun i => (hu i).bounded u)
  · exact tendsto_nhds_unique ev (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => (hu i).value.symm))

theorem SStar.limits (hn : Tendsto n l atTop)
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) (hz : Tendsto z l (𝓝 Z))
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G')) (hh : Tendsto h l (𝓝 H))
    (hu : ∀ i, SStar (n i) (x i) (y i) (z i) (f i) (g i) (h i)) :
    Tri X Y Z F G' H := by
  refine ⟨SUnit.limits hn hx hf (fun i => (hu i).fst),
    SUnit.limits hn hy hg (fun i => (hu i).snd),
    SUnit.limits hn hz hh (fun i => (hu i).trd), ?_⟩
  exact tendsto_nhds_unique ((hf.add hg).add hh) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (hu i).sum.symm))

theorem SUnit.box {i : ℕ} {u a : Vec} (h : SUnit i u a) :
    ‖u‖ ≤ 1 ∧ ‖a‖ ≤ kappa i := by
  have hm : Lattice.N u ≤ 1 := (N_le_G i _).trans_eq h.unit
  have hu (v : Vec) (hv : Lattice.N v = 1) : |dot a v| ≤ kappa i := by
    have he := G_le i v
    rw [hv,mul_one] at he
    have hl := h.neg.bounded v
    rw [dot_neg] at hl
    exact abs_le.mpr ⟨by linarith, (h.bounded _).trans he⟩
  constructor
  · rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ((Lattice.fst_le_N _).trans hm) ((Lattice.snd_le_N _).trans hm)
  · rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    apply max_le
    · simpa [dot] using hu (1,0) (by norm_num [Lattice.N])
    · simpa [dot] using hu (0,1) (by norm_num [Lattice.N])

end Oct.Select
