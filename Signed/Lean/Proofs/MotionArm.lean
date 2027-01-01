import MotionContinuum

/-! Pointwise closed description of straight arms. The new disk only
needs a nonexpanding transport preserving development. The transport
itself need not be given together with a continuity proof. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (U : Mesh V)

structure Arm (p : V → XY) (x y : U.Pt) (u : ℝ → U.Pt) : Prop where
  start : u 0 = x
  finish : u 1 = y
  line : ∀ s ∈ Set.Icc (0:ℝ) 1, U.coords p (u s) = mix s (U.coords p x) (U.coords p y)
  chord : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
    U.oct p (u s) (u t) = N (U.coords p (u s) - U.coords p (u t))

variable {U} {p : V → XY} {x y : U.Pt} {u : ℝ → U.Pt}

theorem Arm.cont (a : U.Arm p x y u) (hp : Positive U.faces (placement p)) :
    ContinuousOn u (Set.Icc (0:ℝ) 1) :=
  U.line_cont hp a.line a.chord

theorem arm_of_line [Finite V] (start : u 0 = x) (finish : u 1 = y)
    (cont : ContinuousOn u (Set.Icc (0:ℝ) 1))
    (line : ∀ s ∈ Set.Icc (0:ℝ) 1, U.coords p (u s) = mix s (U.coords p x) (U.coords p y)) :
    U.Arm p x y u := by
  refine ⟨start,finish,line,?_⟩
  intro s hs t ht
  let w := fun r : ℝ => (1-r)*s+r*t
  have mw : Set.MapsTo w (Set.Icc (0:ℝ) 1) (Set.Icc (0:ℝ) 1) := by
    intro r hr
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hs.1) (mul_nonneg hr.1 ht.1),
      (add_le_add (mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hr.2))
        (mul_le_mul_of_nonneg_left ht.2 hr.1)).trans_eq (by ring)⟩
  have wc : Continuous w := by unfold w; fun_prop
  have hc : ContinuousOn (u ∘ w) (Set.Icc (0:ℝ) 1) := cont.comp wc.continuousOn mw
  have dev : ∀ r ∈ Set.Icc (0:ℝ) 1, U.coords p ((u ∘ w) r) =
      mix r (U.coords p (u s)) (U.coords p (u t)) := by
    intro r hr
    rw [Function.comp_apply,line _ (mw hr),line s hs,line t ht]
    unfold mix w
    module
  refine le_antisymm ?_ ((U.polygon.joined (placement p) (u s) (u t)).chord)
  have q := U.continuous_segment p _ oct_segments hc dev
  rw [Function.comp_apply,Function.comp_apply,show w 0 = s by simp [w],show w 1 = t by simp [w]] at q
  exact q

theorem StraightEdge.arm [Finite V] (h : U.StraightEdge p x y u) : U.Arm p x y u :=
  arm_of_line h.start h.finish h.cont h.line

theorem Arm.push (a : U.Arm p x y u) {T : Mesh V} {F : U.Pt → T.Pt}
    (dev : ∀ x, T.coords p (F x) = U.coords p x)
    (short : ∀ x y, T.oct p (F x) (F y) ≤ U.oct p x y) :
    T.Arm p (F x) (F y) (F ∘ u) := by
  refine ⟨congrArg F a.start,congrArg F a.finish,?_,?_⟩
  · intro s hs
    simp only [Function.comp_apply,dev,a.line _ hs]
  · intro s hs t ht
    refine le_antisymm ?_ (T.polygon.joined _ _ _).chord
    rw [Function.comp_apply,Function.comp_apply,dev,dev,← a.chord _ hs _ ht]
    exact short _ _

theorem Arm.limits [Fintype V] {ι : Type*} {l : Filter ι} [l.NeBot]
    {q : ι → V → XY} {X Y : ι → U.Pt} {z : ι → ℝ → U.Pt}
    (hp : Tendsto q l (𝓝 p)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hz : Tendsto z l (𝓝 u)) (a : ∀ᶠ i in l, U.Arm (q i) (X i) (Y i) (z i)) :
    U.Arm p x y u := by
  have hu (s : ℝ) := tendsto_pi_nhds.mp hz s
  have hr (s : ℝ) := U.coords_limit hp (hu s)
  refine ⟨tendsto_nhds_unique ((hu 0).congr' (a.mono fun i r => r.start)) hx,
    tendsto_nhds_unique ((hu 1).congr' (a.mono fun i r => r.finish)) hy,?_,?_⟩
  · intro s hs
    apply tendsto_nhds_unique ((hr s).congr' (a.mono fun i r => r.line s hs))
    exact (tendsto_const_nhds.smul (U.coords_limit hp hx)).add
      (tendsto_const_nhds.smul (U.coords_limit hp hy))
  · intro s hs t ht
    have c : Continuous N := by unfold N;fun_prop
    apply tendsto_nhds_unique ((U.oct_limit hp (hu s) (hu t)).congr'
      (a.mono fun i r => r.chord s hs t ht))
    exact (c.tendsto _).comp ((hr s).sub (hr t))

end Oct.Motion.Mesh
