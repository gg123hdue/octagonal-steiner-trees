import MotionSmoothStar
/-! Every continuously lifted straight edge whose open part stays away
from the boundary persists as a competitor after a small perturbation
of both endpoints and the entire mesh. Only the endpoints at labels
must retain their specified labels. No generic crossings are assumed. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V) (n : ℕ) (p : V → XY)
  {x y : T.Pt} {s t : ℝ} {z : Triple V} {u : ℝ → T.Pt}

omit [DecidableEq V] in
theorem smooth_mix_norm (w : Triple V) (h : s ≤ t) :
    G n (traceAt w s - traceAt w t) = (t-s) * G n (w.2.1 - w.2.2) := by
  have e : traceAt w s - traceAt w t = (t-s) • (w.2.1 - w.2.2) := by
    unfold traceAt mix
    module
  rw [e,G_smul,abs_of_nonneg (sub_nonneg.mpr h)]

def SmoothLeg (z : Triple V) (u : ℝ → T.Pt) (s t : ℝ) : Prop :=
  ∀ᶠ w in 𝓝 z, ∀ X Y : T.Pt,
    T.Lift w.1 (u s) (traceAt w s) X → T.Lift w.1 (u t) (traceAt w t) Y →
    T.rho n w.1 X Y ≤ G n (traceAt w s - traceAt w t)

theorem smooth_leg_symm (h : T.SmoothLeg n z u s t) : T.SmoothLeg n z u t s := by
  filter_upwards [h] with w hw X Y a b
  rw [show T.rho n w.1 X Y = T.rho n w.1 Y X from (T.reaches n w.1 X Y).comm,
    Oct.Rounded.G_sub_comm]
  exact hw _ _ b a

theorem smooth_leg_join (hp : Positive T.faces (placement p))
    (h : T.StraightEdge p x y u) (s t : ℝ) (hs : 0 < s) (st : s < t) (ht : t ≤ 1)
    (a : T.SmoothLeg n (p,T.coords p x,T.coords p y) u 0 s)
    (b : T.SmoothLeg n (p,T.coords p x,T.coords p y) u s t) :
    T.SmoothLeg n (p,T.coords p x,T.coords p y) u 0 t := by
  have c : Continuous (fun w : Triple V => (w.1,traceAt w s)) := by
    unfold traceAt mix; fun_prop
  have mid := T.lift_interior p hp (h.clear s ⟨hs,st.trans_le ht⟩)
  rw [h.line s ⟨hs.le,st.le.trans ht⟩] at mid
  filter_upwards [a,b,(c.tendsto _).eventually mid] with w left right hw X Y hx hy
  obtain ⟨Z,hz,eq⟩ := hw
  have hz' : T.Lift w.1 (u s) (traceAt w s) Z :=
    ⟨hz,fun i e => ((h.clear s ⟨hs,st.trans_le ht⟩).1 i e).elim,eq⟩
  refine (T.triangle n w.1 X Z Y).trans
    ((add_le_add (left _ _ hx hz') (right _ _ hz' hy)).trans ?_)
  rw [smooth_mix_norm n _ hs.le,smooth_mix_norm n _ st.le,smooth_mix_norm n _ (hs.trans st).le]
  exact le_of_eq (by ring)

theorem smooth_leg_near [Finite V] (hp : Positive T.faces (placement p))
    (h : T.StraightEdge p x y u) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) 1 →
      T.SmoothLeg n (p,T.coords p x,T.coords p y) u s t := by
  let o : Triple V := (p,T.coords p x,T.coords p y)
  have j : Continuous (fun r : ℝ × Triple V =>
      (r.2.1,traceAt r.2 s,traceAt r.2 r.1)) := by
    unfold traceAt mix; fun_prop
  have near := T.near_smooth_star n p hp (u s)
  rw [h.line s hs] at near
  have within := eventually_nhdsWithin_iff.mp ((h.cont s hs).eventually (T.star_near (u s)))
  have charts := ((j.tendsto (s,o)).eventually near).curry_nhds
  filter_upwards [within,charts] with t near_t chart_t ht
  filter_upwards [chart_t] with w chart X Y a b
  exact (chart X Y a (T.star_trans (near_t ht) b.1) b.2.2).le

theorem lift_smooth_edge [Finite V] (hp : Positive T.faces (placement p))
    (h : T.StraightEdge p x y u) :
    ∀ᶠ w : Triple V in 𝓝 (p,T.coords p x,T.coords p y), ∀ X Y : T.Pt,
      T.Lift w.1 x w.2.1 X → T.Lift w.1 y w.2.2 Y → T.rho n w.1 X Y ≤ G n (w.2.1-w.2.2) := by
  have total := close_chain (T.SmoothLeg n (p,T.coords p x,T.coords p y) u)
    (fun s hs => (T.smooth_leg_near n p hp h s hs).mono fun t ht k =>
      ⟨fun _ => T.smooth_leg_symm n (ht k),fun _ => ht k⟩) (T.smooth_leg_join n p hp h)
  simpa [SmoothLeg,traceAt,mix,h.start,h.finish] using total

end Oct.Motion.Mesh
