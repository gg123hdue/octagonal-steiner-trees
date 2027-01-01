import MotionTiltSelect

/-! A second admissible compact family can also be used. In particular
this may be the closure of embedded regular diagrams. The actual lifts
are retained in the selection. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Bridge.Rooted Oct.Arbor Filter
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]

def StateBest (a : Option M ↪ V) (T : Mesh V) (D : Reward T)
    (X : Set (FixedState M J T)) (n : ℕ) (p : V → XY) : Prop :=
  ∀ y ∈ X, objective (endsAt a) Oct.alpha n D y.1 ≤ objective (endsAt a) Oct.alpha n D p ∧
    (objective (endsAt a) Oct.alpha n D y.1 = objective (endsAt a) Oct.alpha n D p →
      radii y.1 ≤ radii p)

structure SelectedIn (A : Tree M J) (a : Option M ↪ V) (T : Mesh V)
    (D : Reward T) (d : ℝ) (X : Set (FixedState M J T)) where
  path : ℕ → FixedState M J T
  limit : FixedState M J T
  tends : Tendsto path commonLimit (𝓝 limit)
  admissible : limit ∈ X
  exact_price : limit.1 ∈ equal A T a (endsAt a) Oct.alpha
  attained : D.goal limit.1 = d
  eventually_best : ∀ᶠ n in commonLimit, path n ∈ X ∧ StateBest a T D X n (path n).1

theorem family_select (A : Tree M J) (a : Option M ↪ V)
    {S : Set (Mesh V)} (D : ∀ T : Mesh V, Reward T) (d : ℝ)
    (X : ∀ T : Mesh V, Set (FixedState M J T))
    (compact : ∀ T ∈ S, IsCompact (X T))
    (sub : ∀ T ∈ S, X T ⊆ states A T a)
    (ref : ∃ T ∈ S, ∃ w ∈ X T, Oct.alpha * price (base T w.1) (endsAt a) = 1 ∧
      (D T).goal w.1 = d)
    (upper : ∀ T ∈ S, ∀ w ∈ X T, Oct.alpha * price (base T w.1) (endsAt a) = 1 →
      (D T).goal w.1 ≤ d) :
    ∃ T ∈ S, Nonempty (SelectedIn A a T (D T) d (X T)) := by
  have : Finite (Mesh V) := Oct.Extremal.finite_mesh
  obtain ⟨R,hR,x,hx,fee,eq⟩ := ref
  let B : Mesh V → Set (V → XY) := fun T => Prod.fst '' X T
  have ne : ∃ T ∈ S, (B T).Nonempty := ⟨R,hR,x.1,x,hx,rfl⟩
  have cmp : ∀ T ∈ S, IsCompact (B T) :=
    fun T hT => (compact T hT).image continuous_fst
  have chosen : ∀ᶠ n in commonLimit, ∃ T : Mesh V, T ∈ S ∧
      ∃ y ∈ X T, StateBest a T (D T) (X T) n y.1 ∧
        1 + eps n * d ≤ objective (endsAt a) Oct.alpha n (D T) y.1 := by
    refine Eventually.of_forall fun n => ?_
    obtain ⟨T,hT,p,⟨w,hw,rfl⟩,best⟩ := choose_max S.toFinite cmp ne
      (fun T => objective (endsAt a) Oct.alpha n (D T))
      (fun T _ => (objective_cont (endsAt a) Oct.alpha n (D T)).continuousOn)
    refine ⟨T,hT,w,hw,fun z hz => best T hT z.1 ⟨z,hz,rfl⟩,?_⟩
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
    hz.mono fun _ h => ⟨h.1,h.2.1⟩⟩⟩

end Oct.Motion.Tilt
