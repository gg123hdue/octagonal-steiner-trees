import MotionTiltGlobal
import MotionTiltThread

/-! Change the selected triangulation before using the local rank
argument. The old and new lifts need not be related continuously.
Retain all coordinates and tree parameters and take a new compact
limit only in the target state space. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Bridge.Rooted Oct.Arbor Filter
open Oct.Extremal (dev)
open scoped Topology
namespace Oct.Motion.Tilt

variable {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
  {S : Set (Mesh V)} {A : Tree M J} {a : Option M ↪ V}
  {D : ∀ T : Mesh V, Reward T} {d : ℝ}
  {X : ∀ T : Mesh V, Set (FixedState M J T)} {T U : Mesh V}

theorem change_mesh (g : SelectedIn A a T (D T) d (X T))
    (global : ∀ᶠ n in commonLimit, GlobalBest a S D X n T (g.path n).1)
    (hU : U ∈ S) (compact : IsCompact (X U)) (sub : X U ⊆ states A U a)
    (ok : Compatible D)
    (near : ∀ᶠ w in 𝓝 g.limit, w ∈ X T → Thread T.faces U.faces w.1 ∧
      ∃ y ∈ X U, y.1 = w.1 ∧ y.2.1 = w.2.1) :
    ∃ f : SelectedIn A a U (D U) d (X U), f.limit.1 = g.limit.1 ∧
      f.limit.2.1 = g.limit.2.1 := by
  obtain ⟨same,y,hy,_⟩ := near.self_of_nhds g.admissible
  have : Nonempty (FixedState M J U) := ⟨y⟩
  have ready : ∀ᶠ n in commonLimit, ∃ q ∈ X U, q.1 = (g.path n).1 ∧
      q.2.1 = (g.path n).2.1 ∧ StateBest a U (D U) (X U) n q.1 := by
    filter_upwards [global,g.eventually_best,g.tends.eventually near] with n best old transfer
    obtain ⟨thread,q,hq,u,v⟩ := transfer old.1
    refine ⟨q,hq,u,v,?_⟩
    intro z hz
    rw [u,ok.objective_eq thread]
    exact best U hU z hz
  obtain ⟨q,hq⟩ := Oct.Select.along_witness ready
  obtain ⟨v,hv,tend⟩ := select_compact compact (hq.mono fun _ h => h.1)
  have p : v.1 = g.limit.1 := tendsto_nhds_unique
    (tend.fst_nhds.congr' (hq.mono fun _ h => h.2.1)) g.tends.fst_nhds
  have lengths : v.2.1 = g.limit.2.1 := tendsto_nhds_unique
    (tend.snd_nhds.fst_nhds.congr' (hq.mono fun _ h => h.2.2.1))
    g.tends.snd_nhds.fst_nhds
  have valid : v.1 ∈ equal A U a (endsAt a) Oct.alpha := by
    refine ⟨⟨_,_,_,sub hv⟩,?_⟩
    change Oct.alpha * price (base U v.1) _ = 1
    rw [p,thread_base same]
    exact g.exact_price.2
  have goal : (D U).goal v.1 = d := by rw [p,(ok T U _ same).1,g.attained]
  exact ⟨⟨q,v,tend,hv,valid,goal,hq.mono fun _ h => ⟨h.1,h.2.2.2⟩⟩,p,lengths⟩

omit [Fintype V] in
theorem nearby_states {w : FixedState M J T}
    (pos : Positive U.faces (dev w.1))
    (go : ∀ᶠ q in 𝓝 w.1, Valid T.faces (dev q) → Thread T.faces U.faces q) :
    ∀ᶠ x in 𝓝 w, x ∈ states A T a → Thread T.faces U.faces x.1 ∧
      ∃ y ∈ states A U a, y.1 = x.1 ∧ y.2.1 = x.2.1 := by
  filter_upwards [(continuous_fst.tendsto w).eventually go,
    (continuous_fst.tendsto w).eventually (U.positive_near w.1 pos)] with x h hp hx
  have same := h hx.valid
  obtain ⟨Y,f⟩ := thread_frozen same (hp.valid U.polygon) hx
  exact ⟨same,(x.1,x.2.1,Y),f,rfl,rfl⟩

end Oct.Motion.Tilt
