import MotionTiltFamily
import MotionTiltRank

/-! The local rank argument requires competitors only inside the
selected family. Admissibility of the bonus can still be checked on
the larger family of weak diagrams. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (dev)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]
    {T : Mesh (Labels M K)} {A : Tree M J} {D : Reward T} {n : ℕ}
    {z : Layout M J K} {X : Set (FixedState M J T)}

def Accessible (T : Mesh (Labels M K)) (z : Layout M J K)
    (X : Set (FixedState M J T)) : Prop :=
  ∃ U ∈ 𝓝 (z.l,z.s), ∀ᶠ a in 𝓝 z.p, z.Feasible U a →
    ∃ s l Y, Frozen z.T T (chosen M K) a s l Y ∧ (a,(l,s),Y) ∈ X

theorem rank_accessible (many : 2 ≤ Fintype.card M)
    (pos : Positive T.faces (dev z.p)) (access : Accessible T z X)
    (best : StateBest (chosen M K) T D X n z.p)
    (support : z.FixedBonus T n (D.smooth n)) :
    IsEmpty K ∧ (z.s = 0 ∨ z.s = 1) ∧ ∃ U, Ranked T U n z.p := by
  obtain ⟨W,hw,near⟩ := access
  have adm : z.Admissible T n W (D.smooth n) := by
    rcases support with line|tests
    · left
      intro v hv
      apply line v
      filter_upwards [hv,(linear_path z.p v).eventually near] with t hf lift
      obtain ⟨s,l,Y,u,_⟩ := lift hf
      exact ⟨s,l,Y,u⟩
    · exact Or.inr tests
  have maximum : z.Maximum T n W Oct.alpha (eps n) (D.smooth n) := by
    filter_upwards [near] with a lift feasible
    obtain ⟨s,l,Y,_,hx⟩ := lift feasible
    exact best (a,(l,s),Y) hx
  obtain ⟨o,_,ex,rigid⟩ := z.rank_polygon T n W Oct.alpha (eps n) (D.smooth n)
    pos hw alpha_pos.le (eps_pos n).le adm maximum many
  obtain ⟨U,l,_,unit,levels,_,positive,F⟩ := rigid.retile ex
  exact ⟨rigid.noFree,rigid.pure,U,by rwa [level_eq many levels],positive,F⟩

end Oct.Motion.Tilt
