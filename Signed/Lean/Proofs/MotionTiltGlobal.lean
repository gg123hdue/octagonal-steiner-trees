import MotionTiltFamily

/-! Retain the global optimality inequality when choosing a limiting
source triangulation. This allows ties to be transferred to a positive
nearby triangulation even when the source limit has a flat face. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Bridge.Rooted Oct.Arbor Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]

def GlobalBest (a : Option M ↪ V) (S : Set (Mesh V)) (D : ∀ T : Mesh V, Reward T)
    (X : ∀ T : Mesh V, Set (FixedState M J T)) (n : ℕ) (T : Mesh V) (p : V → XY) : Prop :=
  ∀ U ∈ S, ∀ y ∈ X U,
    objective (endsAt a) Oct.alpha n (D U) y.1 ≤ objective (endsAt a) Oct.alpha n (D T) p ∧
    (objective (endsAt a) Oct.alpha n (D U) y.1 = objective (endsAt a) Oct.alpha n (D T) p →
      radii y.1 ≤ radii p)

theorem global_select (A : Tree M J) (a : Option M ↪ V)
    {S : Set (Mesh V)} (D : ∀ T : Mesh V, Reward T) (d : ℝ)
    (X : ∀ T : Mesh V, Set (FixedState M J T))
    (compact : ∀ T ∈ S, IsCompact (X T))
    (sub : ∀ T ∈ S, X T ⊆ states A T a)
    (ref : ∃ T ∈ S, ∃ w ∈ X T, Oct.alpha * price (base T w.1) (endsAt a) = 1 ∧
      (D T).goal w.1 = d)
    (upper : ∀ T ∈ S, ∀ w ∈ X T, Oct.alpha * price (base T w.1) (endsAt a) = 1 →
      (D T).goal w.1 ≤ d) :
    ∃ T ∈ S, ∃ g : SelectedIn A a T (D T) d (X T),
      ∀ᶠ n in commonLimit, GlobalBest a S D X n T (g.path n).1 := by
  have : Finite (Mesh V) := Oct.Extremal.finite_mesh
  obtain ⟨R,hR,x,hx,fee,eq⟩ := ref
  let B : Mesh V → Set (V → XY) := fun T => Prod.fst '' X T
  have ne : ∃ T ∈ S, (B T).Nonempty := ⟨R,hR,x.1,x,hx,rfl⟩
  have cmp : ∀ T ∈ S, IsCompact (B T) :=
    fun T hT => (compact T hT).image continuous_fst
  have chosen : ∀ᶠ n in commonLimit, ∃ T : Mesh V, T ∈ S ∧
      ∃ y ∈ X T, GlobalBest a S D X n T y.1 ∧
        1 + eps n * d ≤ objective (endsAt a) Oct.alpha n (D T) y.1 := by
    refine Eventually.of_forall fun n => ?_
    obtain ⟨T,hT,p,⟨w,hw,rfl⟩,best⟩ := choose_max S.toFinite cmp ne
      (fun T => objective (endsAt a) Oct.alpha n (D T))
      (fun T _ => (objective_cont (endsAt a) Oct.alpha n (D T)).continuousOn)
    refine ⟨T,hT,w,hw,fun U hU z hz => best U hU z.1 ⟨z,hz,rfl⟩,?_⟩
    rw [← eq]
    exact (reference (endsAt a) Oct.alpha n (D R) alpha_pos.le fee).trans
      (best R hR x.1 ⟨x,hx,rfl⟩).1
  obtain ⟨T,H⟩ := select_finite chosen
  obtain ⟨_,hT,w,_⟩ := H.exists
  have : Nonempty (FixedState M J T) := ⟨w⟩
  obtain ⟨z,hz⟩ := Oct.Select.along_witness (H.mono fun _ h => h.2)
  obtain ⟨v,hv,conv⟩ := select_compact (compact T hT) (hz.mono fun _ h => h.1)
  have dom : ∀ᶠ i in commonLimit, (z i).1 ∈ domain A T a :=
    hz.mono fun i h => ⟨(z i).2.1.2,(z i).2.1.1,(z i).2.2,sub T hT h.1⟩
  obtain ⟨valid,reward⟩ := saturate_domain (D T) along_id conv.fst_nhds dom
    (hz.mono fun _ h => h.2.2)
  exact ⟨T,hT,⟨z,v,conv,hv,valid,(upper T hT v hv valid.2).antisymm reward,
    hz.mono fun _ h => ⟨h.1,h.2.1 T hT⟩⟩,hz.mono fun _ h => h.2.1⟩

end Oct.Motion.Tilt
