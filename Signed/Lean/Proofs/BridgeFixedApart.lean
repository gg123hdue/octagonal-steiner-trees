import BridgeFixedRods
/-! Simultaneous closed-segment tests for every endpoint and every pair of nonincident rods. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

open Oct.Extremal (plain)
open Oct.Arbor (anchors)

namespace Rods
variable {e f : M ⊕ J} {v : Node M J} {x : T.Pt}

theorem cases_of_segment (pos : Positive T.faces (dev p))
    (q : segment A T p lift e x) :
    x = lift (A.parent e) ∨ x = lift (some e) ∨
      (T.oct p (lift (A.parent e)) x < T.oct p (lift (A.parent e)) (lift (some e)) ∧
       T.oct p x (lift (some e)) < T.oct p (lift (A.parent e)) (lift (some e))) := by
  by_cases a : x = lift (A.parent e)
  · exact .inl a
  by_cases b : x = lift (some e)
  · exact .inr (.inl b)
  have sep (u v : T.Pt) (k : u ≠ v) : 0 < T.oct p u v :=
    ((T.polygon.travel _).nn u v).lt_of_ne fun eq =>
      k ((T.polygon.dist_zero pos _ _).mp eq.symm)
  exact .inr (.inr ⟨(lt_add_of_pos_right _ (sep _ _ b)).trans_le q,
    (lt_add_of_pos_left _ (sep _ _ (Ne.symm a))).trans_le q⟩)

variable [Fintype M] [Fintype J]

theorem genuine (h : Frozen A T a p s l lift)
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (pos : Positive T.faces (dev p)) (full : ∀ e, 0 < l e) : Apart A T p lift := by
  have best := h.cheapest level
  have live (e) : 0 < T.oct p (lift (A.parent e)) (lift (some e)) :=
    (full e).trans_eq (h.distance e).symm
  have distinct := Arbor.injective best live
  have nodes (e : M ⊕ J) (v : Node M J) (u : segment A T p lift e (lift v)) :
      endAt A e v := by
    rcases cases_of_segment pos u with r|r|⟨b,c⟩
    · exact .inl (distinct r)
    · exact .inr (distinct r)
    exact (best.lens (Arbor.occurs A lift e)
      ((A.connected lift (A.parent e)).symm.trans (A.connected lift v)) b c).elim
  refine ⟨distinct,nodes,?_⟩
  intro e f ne z ez fz
  rcases cases_of_segment pos ez with rfl|rfl|⟨b,c⟩
  · exact ⟨_,.inl rfl,nodes f _ fz⟩
  · exact ⟨_,.inr rfl,nodes f _ fz⟩
  exact (best.separate (Arbor.occurs A lift e) (Arbor.occurs A lift f)
    (fun eq => ne (Option.some.inj (distinct (congrArg Prod.snd eq)))) b c (live f) fz).elim

variable [Fintype V] {w : FixedState M J T}

omit [Fintype M] [Fintype J] in
theorem segment_closed (A : Motion.Tree M J) (T : Motion.Mesh V) (e : M ⊕ J) :
    IsClosed {q : FixedState M J T × T.Pt | segment A T q.1.1 q.1.2.2 e q.2} := by
  unfold segment
  apply isClosed_le
  · apply Continuous.add
    · apply continuous_iff_continuousAt.mpr
      intro z
      exact T.oct_limit (q:=fun q : FixedState M J T × T.Pt => q.1.1)
        (continuous_fst.comp continuous_fst).continuousAt
        ((continuous_apply _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt
        continuous_snd.continuousAt
    · apply continuous_iff_continuousAt.mpr
      intro z
      exact T.oct_limit (q:=fun q : FixedState M J T × T.Pt => q.1.1)
        (continuous_fst.comp continuous_fst).continuousAt continuous_snd.continuousAt
        ((continuous_apply _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact T.oct_limit (q:=fun q : FixedState M J T × T.Pt => q.1.1)
      (continuous_fst.comp continuous_fst).continuousAt
      ((continuous_apply _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt
      ((continuous_apply _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousAt

theorem Apart.near (h : Apart A T w.1 w.2.2) :
    ∀ᶠ z in 𝓝 w, Apart A T z.1 z.2.2 := by
  let X := FixedState M J T
  have site (i) : Continuous (fun q : X => q.2.2 i) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  have one : ∀ᶠ z in 𝓝 w, ∀ i j, z.2.2 i = z.2.2 j → i=j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i = j
    · exact Eventually.of_forall fun _ _ => ne
    have cl := isClosed_eq (site i) (site j)
    have sep : ∀ᶠ z in 𝓝 w, z.2.2 i ≠ z.2.2 j :=
      cl.isOpen_compl.mem_nhds (h.inject.ne ne)
    exact sep.mono fun _ g eq => (g eq).elim
  have two : ∀ᶠ z in 𝓝 w, ∀ e v, segment A T z.1 z.2.2 e (z.2.2 v) → endAt A e v := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun v => ?_
    by_cases good : endAt A e v
    · exact Eventually.of_forall fun _ _ => good
    have cl := (segment_closed A T e).preimage (continuous_id.prodMk (site v))
    have sep : ∀ᶠ z in 𝓝 w, ¬ segment A T z.1 z.2.2 e (z.2.2 v) :=
      cl.isOpen_compl.mem_nhds (fun k => good (h.nodes e v k))
    exact sep.mono fun _ g eq => (g eq).elim
  have both : ∀ᶠ z in 𝓝 w, ∀ e f, e ≠ f → ∀ x, segment A T z.1 z.2.2 e x →
      segment A T z.1 z.2.2 f x → share A e f := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun f => ?_
    by_cases ne : e=f
    · exact Eventually.of_forall fun _ k => (k ne).elim
    by_cases good : share A e f
    · exact Eventually.of_forall fun _ _ _ _ _ => good
    let E := {q : X × T.Pt | segment A T q.1.1 q.1.2.2 e q.2 ∧
                                  segment A T q.1.1 q.1.2.2 f q.2}
    have cl : IsClosed (Prod.fst '' E) := isClosedMap_fst_of_compactSpace E
      ((segment_closed A T e).inter (segment_closed A T f))
    have out : w ∉ Prod.fst '' E := by
      rintro ⟨⟨z,u⟩,⟨ue,uf⟩,rfl⟩
      exact good (h.separated e f ne u ue uf)
    have sep : ∀ᶠ z in 𝓝 w, z ∉ Prod.fst '' E := cl.isOpen_compl.mem_nhds out
    exact sep.mono fun z g _ u ue uf => (g ⟨(z,u),⟨ue,uf⟩,rfl⟩).elim
  filter_upwards [one,two,both] with z a b c
  exact ⟨fun _ _ => a _ _,b,c⟩
end Rods

end Oct.Bridge.Rooted
