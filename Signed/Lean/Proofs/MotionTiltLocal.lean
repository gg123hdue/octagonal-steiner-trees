import MotionTiltAccess
import BridgeFixedClean

/-! Local closure version. Openness is required at the selected state,
not for every lift above the same limiting placement. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Bridge.Rooted Oct.Lattice Oct.Arbor Filter
open Oct.Extremal (dev plain)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]
    {T : Mesh (Labels M K)} {A : Tree M J} {D : Reward T} {d : ℝ}
    {X : Set (FixedState M J T)}

structure InteriorState (A : Tree M J) (T : Mesh (Labels M K))
    (X : Set (FixedState M J T)) (w : FixedState M J T) : Prop where
  pos : Positive T.faces (dev w.1)
  full : ∀ e, 0 < w.2.1.1 e
  inner : ∀ j, T.Interior (w.2.2 (joint j))
  slack : ∀ i, sqLen (w.1 i) < 4
  near : ∀ᶠ y in 𝓝 w, y ∈ states A T (chosen M K) → y ∈ X

variable (g : SelectedIn A (chosen M K) T D d X)

theorem SelectedIn.ranked (many : 2 ≤ Fintype.card M)
    (sub : X ⊆ states A T (chosen M K))
    (good : InteriorState A T X g.limit)
    (access : ∀ w ∈ X, Live A T w.1 w.2.1.1 w.2.2 → InteriorState A T X w →
      ∃ z : Layout M J K, z.T = A ∧ z.p = w.1 ∧ z.s = w.2.1.2 ∧ Accessible T z X)
    (support : ∀ n (z : Layout M J K), z.T = A →
      Positive T.faces (dev z.p) → z.FixedBonus T n (D.smooth n)) :
    IsEmpty K ∧ (g.limit.2.1.2 = 0 ∨ g.limit.2.1.2 = 1) ∧
    ∃ U, ∀ᶠ n in commonLimit, Ranked T U n (g.path n).1 := by
  have hlimit := sub g.admissible
  have high : 1 ≤ Oct.alpha * plain T.faces (anchors T (chosen M K)) g.limit.1 := by
    rw [anchors,plain_eq]
    exact g.exact_price.2.ge
  have clean := hlimit.clean_rods good.pos high
  have lives := fixed_live_near hlimit many good.pos good.full good.inner clean g.tends
    (g.eventually_best.mono fun _ h => sub h.1)
  have h : ∀ᶠ n in commonLimit, IsEmpty K ∧
      ((g.path n).2.1.2 = 0 ∨ (g.path n).2.1.2 = 1) ∧
      ∃ U, Ranked T U n (g.path n).1 := by
    filter_upwards [lives,g.eventually_best,fixed_slack good.slack g.tends,
      g.tends.eventually good.near.eventually_nhds] with n live ready slack near
    obtain ⟨z,za,zp,zs,acc⟩ := access _ ready.1 live ⟨live.pos,live.full,live.inner,slack,near⟩
    have pos : Positive T.faces (dev z.p) := by rw [zp]; exact live.pos
    have best : StateBest (chosen M K) T D X n z.p := by rw [zp]; exact ready.2
    rw [← zs,← zp]
    exact rank_accessible many pos acc best (support n z za pos)
  obtain ⟨_,empty,_⟩ := h.exists
  have : Finite (Mesh (Labels M K)) := Oct.Extremal.finite_mesh
  refine ⟨empty,?_,select_finite (h.mono fun _ e => e.2.2)⟩
  have closed : IsClosed ({0,1} : Set ℝ) := Set.Finite.isClosed (by simp)
  exact closed.mem_of_tendsto g.tends.snd_nhds.fst_nhds.snd_nhds
    (h.mono fun _ e => e.2.1)

end Oct.Motion.Tilt
