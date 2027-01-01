import MotionTiltBudget
import OctSequence

/-! Freeze a triangulation only after optimizing over the full finite
family. The limiting state includes the original lifts as well as the
positions, direction parameter and lengths. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Lattice Oct.Bridge.Rooted Oct.Arbor Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]

def LocalBest (A : Tree M J) (a : Option M ↪ V) (T : Mesh V)
    (D : Reward T) (n : ℕ) (p : V → XY) : Prop :=
  ∀ q ∈ domain A T a,
    objective (endsAt a) Oct.alpha n D q ≤ objective (endsAt a) Oct.alpha n D p ∧
    (objective (endsAt a) Oct.alpha n D q = objective (endsAt a) Oct.alpha n D p →
      radii q ≤ radii p)

structure Selected (A : Tree M J) (a : Option M ↪ V) (T : Mesh V)
    (D : Reward T) (d : ℝ) where
  path : ℕ → FixedState M J T
  limit : FixedState M J T
  tends : Tendsto path commonLimit (𝓝 limit)
  admissible : limit ∈ states A T a
  exact_price : limit.1 ∈ equal A T a (endsAt a) Oct.alpha
  attained : D.goal limit.1 = d
  eventually_best : ∀ᶠ n in commonLimit, path n ∈ states A T a ∧ LocalBest A a T D n (path n).1

theorem compact_select (A : Tree M J) (a : Option M ↪ V)
    {S : Set (Mesh V)} (D : ∀ T : Mesh V, Reward T) (d : ℝ)
    (ref : ∃ T ∈ S, ∃ p ∈ equal A T a (endsAt a) Oct.alpha, (D T).goal p = d)
    (upper : ∀ T ∈ S, ∀ p ∈ equal A T a (endsAt a) Oct.alpha, (D T).goal p ≤ d) :
    ∃ T ∈ S, Nonempty (Selected A a T (D T) d) := by
  have : Finite (Mesh V) := Oct.Extremal.finite_mesh
  obtain ⟨R,hR,x,hx,eq⟩ := ref
  have ne : ∃ T ∈ S, (domain A T a).Nonempty := ⟨R,hR,x,hx.1⟩
  have chosen : ∀ᶠ n in commonLimit, ∃ T : Mesh V, T ∈ S ∧
      ∃ y ∈ states A T a, LocalBest A a T (D T) n y.1 ∧
        1 + eps n * d ≤ objective (endsAt a) Oct.alpha n (D T) y.1 := by
    refine Eventually.of_forall fun n => ?_
    obtain ⟨T,hT,p,⟨s,l,Y,h⟩,best⟩ := choose_frozen (endsAt a) Oct.alpha n S.toFinite D ne
    refine ⟨T,hT,(p,(l,s),Y),h,best T hT,?_⟩
    rw [← eq]
    exact (reference (endsAt a) Oct.alpha n (D R) alpha_pos.le hx.2).trans
      (best R hR x hx.1).1
  obtain ⟨T,H⟩ := select_finite chosen
  obtain ⟨_,hT,w,_⟩ := H.exists
  have : Nonempty (FixedState M J T) := ⟨w⟩
  obtain ⟨z,hz⟩ := Oct.Select.along_witness (H.mono fun _ h => h.2)
  have ok : ∀ᶠ i in commonLimit, z i ∈ states A T a := hz.mono fun _ h => h.1
  obtain ⟨v,hv,conv⟩ := select_compact (states_compact A T a) ok
  have dom : ∀ᶠ i in commonLimit, (z i).1 ∈ domain A T a :=
    ok.mono fun i h => ⟨(z i).2.1.2,(z i).2.1.1,(z i).2.2,h⟩
  obtain ⟨valid,_,reward⟩ := saturate_optimum (D T) along_id conv.fst_nhds dom
    (hz.mono fun _ h => h.2.2) (upper T hT)
  exact ⟨T,hT,⟨z,v,conv,hv,valid,reward,hz.mono fun _ h => ⟨h.1,h.2.1⟩⟩⟩

end Oct.Motion.Tilt
