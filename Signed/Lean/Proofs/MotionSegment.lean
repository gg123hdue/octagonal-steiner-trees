import MotionOct
import MotionCover

/-! Every continuously lifted straight edge whose open part stays away
from the boundary persists as a competitor after a small perturbation
of both endpoints and the entire mesh. Only the endpoints at labels
must retain their specified labels. No generic crossings are assumed. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V) (p : V → XY)
  {x y : T.Pt} {s t : ℝ} {z : Triple V} {u : ℝ → T.Pt}

def traceAt (w : Triple V) (t : ℝ) : XY := mix t w.2.1 w.2.2

omit [DecidableEq V] in
theorem mix_norm (w : Triple V) (h : s ≤ t) :
    N (traceAt w s - traceAt w t) = (t-s) * N (w.2.1 - w.2.2) := by
  have e : traceAt w s - traceAt w t = (t-s) • (w.2.1 - w.2.2) := by
    unfold traceAt mix
    module
  rw [e,N_smul,abs_of_nonneg (sub_nonneg.mpr h)]

/-- Input regularity along a single edge, required only at the original
development. The open edge must avoid labels and exposed sides. -/
structure StraightEdge (p : V → XY) (x y : T.Pt) (u : ℝ → T.Pt) : Prop where
  start : u 0 = x
  finish : u 1 = y
  cont : ContinuousOn u (Set.Icc (0:ℝ) 1)
  line : ∀ t ∈ Set.Icc (0:ℝ) 1, T.coords p (u t) = mix t (T.coords p x) (T.coords p y)
  clear : ∀ t ∈ Set.Ioo (0:ℝ) 1, T.Interior (u t)

def Leg (z : Triple V) (u : ℝ → T.Pt) (s t : ℝ) : Prop :=
  ∀ᶠ w in 𝓝 z, ∀ X Y : T.Pt,
    T.Lift w.1 (u s) (traceAt w s) X → T.Lift w.1 (u t) (traceAt w t) Y →
    T.oct w.1 X Y ≤ N (traceAt w s - traceAt w t)

theorem leg_symm (h : T.Leg z u s t) : T.Leg z u t s := by
  filter_upwards [h] with w hw X Y a b
  rw [T.oct_symm,N_sub_comm]
  exact hw _ _ b a

theorem leg_join (hp : Positive T.faces (placement p))
    (h : T.StraightEdge p x y u) (s t : ℝ) (hs : 0 < s) (st : s < t) (ht : t ≤ 1)
    (a : T.Leg (p,T.coords p x,T.coords p y) u 0 s)
    (b : T.Leg (p,T.coords p x,T.coords p y) u s t) :
    T.Leg (p,T.coords p x,T.coords p y) u 0 t := by
  have c : Continuous (fun w : Triple V => (w.1,traceAt w s)) := by
    unfold traceAt mix; fun_prop
  have mid := T.lift_interior p hp (h.clear s ⟨hs,st.trans_le ht⟩)
  rw [h.line s ⟨hs.le,st.le.trans ht⟩] at mid
  filter_upwards [a,b,(c.tendsto _).eventually mid] with w left right hw X Y hx hy
  obtain ⟨Z,hz,eq⟩ := hw
  have hz' : T.Lift w.1 (u s) (traceAt w s) Z :=
    ⟨hz,fun i e => ((h.clear s ⟨hs,st.trans_le ht⟩).1 i e).elim,eq⟩
  refine (T.oct_triangle w.1 X Z Y).trans
    ((add_le_add (left _ _ hx hz') (right _ _ hz' hy)).trans ?_)
  rw [mix_norm _ hs.le,mix_norm _ st.le,mix_norm _ (hs.trans st).le]
  exact le_of_eq (by ring)

theorem leg_near [Finite V] (hp : Positive T.faces (placement p))
    (h : T.StraightEdge p x y u) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) 1 →
      T.Leg (p,T.coords p x,T.coords p y) u s t := by
  let o : Triple V := (p,T.coords p x,T.coords p y)
  have j : Continuous (fun r : ℝ × Triple V =>
      (r.2.1,traceAt r.2 s,traceAt r.2 r.1)) := by
    unfold traceAt mix; fun_prop
  have near := T.near_star p hp (u s)
  rw [h.line s hs] at near
  have within := eventually_nhdsWithin_iff.mp ((h.cont s hs).eventually (T.star_near (u s)))
  have charts := ((j.tendsto (s,o)).eventually near).curry_nhds
  filter_upwards [within,charts] with t near_t chart_t ht
  filter_upwards [chart_t] with w chart X Y a b
  exact (chart X Y a (T.star_trans (near_t ht) b.1) b.2.2).le

theorem lift_edge [Finite V] (hp : Positive T.faces (placement p))
    (h : T.StraightEdge p x y u) :
    ∀ᶠ w : Triple V in 𝓝 (p,T.coords p x,T.coords p y), ∀ X Y : T.Pt,
      T.Lift w.1 x w.2.1 X → T.Lift w.1 y w.2.2 Y → T.oct w.1 X Y ≤ N (w.2.1-w.2.2) := by
  have total := close_chain (T.Leg (p,T.coords p x,T.coords p y) u)
    (fun s hs => (T.leg_near p hp h s hs).mono fun t ht k =>
      ⟨fun _ => T.leg_symm (ht k),fun _ => ht k⟩) (T.leg_join p hp h)
  simpa [Leg,traceAt,mix,h.start,h.finish] using total

end Oct.Motion.Mesh
