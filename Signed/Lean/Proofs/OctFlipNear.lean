import OctFlipLocal

/-! A flip chosen at a collinear face persists on a whole
neighbourhood of weakly oriented drawings. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Marked
open Finset Filter Oct.Motion
open Oct.Extremal (dev)
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {p : V → XY}
  {i j u v : V} {t : ℝ}

theorem FlipRun.stable (r : FlipRun p D B) :
    ∀ᶠ q in 𝓝 p, Valid D (dev q) → LocalFlip D B q := by
  induction r with
  | refl g =>
    exact Eventually.of_forall fun _ v => ⟨v,Thread.refl g _,fun h => ⟨h,Thread.refl g _⟩⟩
  | more _ q nz cover ih =>
    obtain ⟨r,h⟩ := q.axis nz cover
    filter_upwards [ih,h.nearby] with p a b
    intro valid
    obtain ⟨i,t,s⟩ := a valid
    obtain ⟨j,u,w⟩ := b.local_flip q.disk q.first q.second q.diff q.different i
    exact ⟨j,t.trans u,fun g => ⟨(w (s g).1).1,((w (s g).1).2).trans (s g).2⟩⟩

theorem FlipRun.nearby (r : FlipRun p D B) :
    ∀ᶠ q in 𝓝 p, Valid D (dev q) → Valid B (dev q) ∧ Thread D B q :=
  r.stable.mono fun _ k v => ⟨(k v).1,(k v).2.1⟩

theorem FlipRun.start (r : FlipRun p D B) : Polygon D := by
  induction r with
  | refl g => exact g
  | more _ _ _ _ ih => exact ih

theorem FlipRun.nearby_pos (r : FlipRun p D B) :
    ∀ᶠ q in 𝓝 p, Positive D (dev q) → Positive B (dev q) :=
  r.stable.mono fun _ k v => ((k (v.valid r.start)).2.2 v).1

theorem FlipRun.nearby_rev (r : FlipRun p D B) :
    ∀ᶠ q in 𝓝 p, Positive D (dev q) → Thread B D q :=
  r.stable.mono fun _ k v => ((k (v.valid r.start)).2.2 v).2

end Oct.Marked
