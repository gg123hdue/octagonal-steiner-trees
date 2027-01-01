import MotionTiltLocalUnit
import BridgeFixedApproach

/-! A compact restriction in the *full* state space, with no need
for a condition on unselected lifts above the maximizing position. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (dev)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J K : Type} [DecidableEq M] [DecidableEq K]
    [Fintype M] [Fintype J] [Fintype K]
    {T : Mesh (Labels M K)} {A : Tree M J}
    {X : Set (FixedState M J T)} {w : FixedState M J T}

theorem InteriorState.access (good : InteriorState A T X w)
    (adm : w ∈ states A T (chosen M K)) (live : Live A T w.1 w.2.1.1 w.2.2) :
    ∃ z : Layout M J K, z.T = A ∧ z.p = w.1 ∧ z.s = w.2.1.2 ∧ Accessible T z X := by
  obtain ⟨z,za,zp,zl,zs,r,ry⟩ := adm.layout_sites live
  refine ⟨z,za,zp,zs,?_⟩
  let S := {v : FixedState M J T | v ∈ states A T (chosen M K) → v ∈ X}
  have close : S ∈ 𝓝 (z.p,(z.l,z.s),r.site) := by
    rw [zp,zl,zs,ry]
    exact good.near
  have pos : Positive T.faces (dev z.p) := by rw [zp]; exact good.pos
  have one : ∑ e, z.l e = 1 := by rw [zl]; exact adm.one
  have slack : ∀ i, sqLen (z.p i) < 4 := by rw [zp]; exact good.slack
  obtain ⟨U,hu,near⟩ := neighbourhood_compatible r pos one slack close
  refine ⟨U,hu,?_⟩
  filter_upwards [near] with q witness hf
  obtain ⟨s,l,Y,h,hS⟩ := witness hf
  refine ⟨s,l,Y,h,hS ?_⟩
  rw [← za]
  exact h

theorem unit_maximum_on (A : Tree M J) {S : Set (Mesh (Labels M K))}
    (D : ∀ T : Mesh (Labels M K), Reward T) (d : ℝ)
    (X : ∀ T : Mesh (Labels M K), Set (FixedState M J T))
    (many : 2 ≤ Fintype.card M)
    (compact : ∀ T ∈ S, IsCompact (X T))
    (sub : ∀ T ∈ S, X T ⊆ states A T (chosen M K))
    (ref : ∃ T ∈ S, ∃ w ∈ X T, Oct.alpha * price (base T w.1) (marked M K) = 1 ∧
      (D T).goal w.1 = d)
    (upper : ∀ T ∈ S, ∀ w ∈ X T, Oct.alpha * price (base T w.1) (marked M K) = 1 →
      (D T).goal w.1 ≤ d)
    (good : ∀ T ∈ S, ∀ w ∈ X T, Oct.alpha * price (base T w.1) (marked M K) = 1 →
      (D T).goal w.1 = d → InteriorState A T (X T) w)
    (support : ∀ T ∈ S, ∀ n (z : Layout M J K), z.T = A →
      Positive T.faces (dev z.p) → z.FixedBonus T n ((D T).smooth n)) :
    ∃ T ∈ S, ∃ w ∈ X T, Oct.alpha * price (base T w.1) (marked M K) = 1 ∧
      (D T).goal w.1 = d ∧ IsEmpty K ∧ (w.2.1.2 = 0 ∨ w.2.1.2 = 1) ∧
      ∃ (U : Mesh (Labels M K)) (Y : Tree.Node M J → U.Pt),
        Frozen A U (chosen M K) w.1 w.2.1.2 w.2.1.1 Y ∧
        Positive U.faces (dev w.1) ∧ base U w.1 = base T w.1 ∧
        UnitMesh U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • w.1)) ∧
        Positive U.faces (dev ((Oct.alpha * (Fintype.card M : ℝ)) • w.1)) := by
  obtain ⟨T,hT,⟨g⟩⟩ := family_select A (chosen M K) D d X compact sub ref upper
  have nice := good T hT _ g.admissible g.exact_price.2 g.attained
  obtain ⟨empty,pure,U,rank⟩ := g.ranked many (sub T hT) nice
    (fun _ h live proper => proper.access (sub T hT h) live) (support T hT)
  exact ⟨T,hT,g.limit,g.admissible,g.exact_price.2,g.attained,empty,pure,U,
    g.normalize many (sub T hT) rank⟩

end Oct.Motion.Tilt
