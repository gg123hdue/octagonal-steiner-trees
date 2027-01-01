import MotionScene

/-! Closedness of individual straight arms, varying developments and endpoints.
Only the limiting disk must be positive. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Filter
open scoped Topology
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] [Fintype V] (U : Mesh V)
    {ι : Type*} {l : Filter ι} [l.NeBot] {p : V → XY} {x y : U.Pt}
    {q : ι → V → XY} {X Y : ι → U.Pt}

theorem straight_closed (hp : Positive U.faces (placement p))
    (hq : Tendsto q l (𝓝 p)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (ok : ∀ᶠ i in l, ∃ u : ℝ → U.Pt, u 0 = X i ∧ u 1 = Y i ∧
      ContinuousOn u (Set.Icc (0:ℝ) 1) ∧ ∀ s ∈ Set.Icc (0:ℝ) 1,
        U.coords (q i) (u s) = mix s (U.coords (q i) (X i)) (U.coords (q i) (Y i))) :
    ∃ u : ℝ → U.Pt, u 0 = x ∧ u 1 = y ∧ ContinuousOn u (Set.Icc (0:ℝ) 1) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, U.coords p (u s) = mix s (U.coords p x) (U.coords p y) := by
  classical
  let L := Ultrafilter.of l
  have sub : (L : Filter ι) ≤ l := Ultrafilter.of_le _
  have h (i : ι) : ∃ u, (∃ v, U.Arm (q i) (X i) (Y i) v) →
      U.Arm (q i) (X i) (Y i) u := by
    by_cases e : ∃ u, U.Arm (q i) (X i) (Y i) u
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨fun _ => x,fun g => (e g).elim⟩
  choose z hz using h
  obtain ⟨u,_,hu⟩ := compact_pick (a:=z) (l:=L) isCompact_univ
    (Eventually.of_forall (fun _ => Set.mem_univ _))
  suffices a : U.Arm p x y u from ⟨u,a.start,a.finish,a.cont hp,a.line⟩
  apply Arm.limits (hq.mono_left sub) (hx.mono_left sub) (hy.mono_left sub) hu
  filter_upwards [ok.filter_mono sub] with i g
  obtain ⟨v,a,b,c,d⟩ := g
  exact hz i ⟨v,arm_of_line a b c d⟩

end Oct.Motion.Mesh
