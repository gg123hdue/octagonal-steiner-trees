import MarkedPathEdge
import MotionClosed
import BridgeStrand

/-!
Pass from straight positive smooth edges to lifted octagonal strands.
The common limiting mesh may contain collapsed edges. No open-edge
regularity or positive lower bound on their lengths is passed to the limit.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Smooth Filter
open scoped Topology

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {n : ℕ} {hp : Positive T.faces (Mesh.placement p)}
  {x y : T.Pt} {γ : ℝ → T.Pt}

/-- A straight lift simultaneously realizes all smooth distances. -/
theorem strand_cost (h : Strand T p x y γ) (j : ℕ) :
    T.rho j p x y = G j (T.coords p y - T.coords p x) := by
  have m := T.continuous_segment p _ (smooth_segments j) h.cont h.line
  rw [h.start,h.finish] at m
  rw [Rounded.G_sub_comm]
  exact le_antisymm m (T.rho_lower j p x y)

theorem edge_cost (h : T.StraightEdge p x y γ) (j : ℕ) :
    T.rho j p x y = G j (T.coords p y - T.coords p x) :=
  strand_cost (T:=T) (p:=p) (γ:=γ) ⟨h.start,h.finish,h.cont,h.line⟩ j

theorem Chord.cost (h : Chord (T.surface n p hp) x y γ) :
    (T.surface n p hp).d x y = G n (T.coords p y - T.coords p x) :=
  strand_cost (T:=T) (p:=p) (γ:=γ) ⟨h.start,h.finish,h.cont,h.line⟩ n

theorem strand_limit (hp : Positive T.faces (Mesh.placement p))
    {ι : Type*} {l : Filter ι} [l.NeBot] {q : ι → V → XY} {X Y : ι → T.Pt}
    (hq : Tendsto q l (𝓝 p)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (e : ∀ᶠ i in l, ∃ u, Strand T (q i) (X i) (Y i) u) :
    ∃ γ, Strand T p x y γ := by
  let _ := Fintype.ofFinite V
  have a := T.straight_closed hp hq hx hy
  obtain ⟨γ,h₀,h₁,hc,hl⟩ := a (by
    filter_upwards [e] with i hi
    obtain ⟨u,h⟩ := hi
    exact ⟨u,h.start,h.finish,h.cont,h.line⟩)
  exact ⟨γ,h₀,h₁,hc,hl⟩

/-- In particular this works directly with the filter Oct.commonLimit. -/
theorem edge_limit (hp : Positive T.faces (Mesh.placement p))
    {l : Filter ℕ} [l.NeBot] {X Y : ℕ → T.Pt}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (e : ∀ᶠ i in l, ∃ u, T.StraightEdge p (X i) (Y i) u ∧
      Chord (T.surface i p hp) (X i) (Y i) u) :
    ∃ γ, Strand T p x y γ := by
  apply strand_limit hp tendsto_const_nhds hx hy
  filter_upwards [e] with i hi
  obtain ⟨u,h,_⟩ := hi
  exact ⟨u,h.start,h.finish,h.cont,h.line⟩

set_option maxHeartbeats 600000 in
omit [Finite V] in
theorem rho_limit {l : Filter ℕ} {X Y : ℕ → T.Pt}
    (hl : l ≤ atTop) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) (p : V → XY) :
    Tendsto (fun i => T.rho i p (X i) (Y i)) l (𝓝 (T.oct p x y)) := by
  have cont : Continuous (fun z : T.Pt × T.Pt => T.oct p z.1 z.2) :=
    continuous_intrinsic closed_panel panel_cover (continuous_develop _ _)
      (T.polygon.joined _)
  have lo : Tendsto (fun i => T.oct p (X i) (Y i)) l (𝓝 (T.oct p x y)) :=
    by exact (cont.tendsto (x,y)).comp (hx.prodMk_nhds hy)
  have hi := (kappa_one.mono_left hl).mul lo
  rw [one_mul] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun i => (Extremal.sm_bounds T.polygon p i (X i) (Y i)).1)
    (fun i => (Extremal.sm_bounds T.polygon p i (X i) (Y i)).2)

end Oct.Marked
