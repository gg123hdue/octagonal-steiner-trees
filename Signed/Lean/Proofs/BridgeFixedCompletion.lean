import BridgeFixedApart
/-! The compact closure of genuinely embedded regular drawings. It is kept distinct from the larger closed weak domain. -/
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
variable [Fintype M] [Fintype J]

def diagrams (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V) :
    Set (FixedState M J T) :=
  {w | w ∈ states A T a ∧ Live A T w.1 w.2.1.1 w.2.2 ∧
    ∃ γ : M ⊕ J → ℝ → T.Pt, Embedded A w.2.2 γ ∧
      ∀ e, T.StraightEdge w.1 (w.2.2 (A.parent e)) (w.2.2 (some e)) (γ e)}

def completion (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V) :
    Set (FixedState M J T) := closure (diagrams A T a)

theorem diagrams_completion : diagrams A T a ⊆ completion A T a := subset_closure

theorem completion_approach {w : FixedState M J T} (h : w ∈ completion A T a) :
    (𝓝[diagrams A T a] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h

variable [Fintype V] {w : FixedState M J T} {ι : Type*}
    {F : Filter ι} {z : ι → FixedState M J T}

theorem completion_states : completion A T a ⊆ states A T a :=
  closure_minimal (fun _ h => h.1) (states_closed A T a)

theorem completion_compact (A : Motion.Tree M J) (T : Motion.Mesh V) (a : Option M ↪ V) :
    IsCompact (completion A T a) :=
  (states_compact A T a).of_isClosed_subset isClosed_closure completion_states

theorem diagram_of_apart (h : w ∈ states A T a) (live : Live A T w.1 w.2.1.1 w.2.2)
    (apart : Rods.Apart A T w.1 w.2.2) : w ∈ diagrams A T a := by
  choose γ edge using live.edges
  exact ⟨h,live,γ,apart.embedded h.toFixed h.lo h.hi live.full edge,edge⟩

theorem diagram_of_live (h : w ∈ states A T a)
    (level : 1 ≤ alpha * plain T.faces (anchors T a) w.1)
    (live : Live A T w.1 w.2.1.1 w.2.2) : w ∈ diagrams A T a :=
  diagram_of_apart h live (Rods.genuine h level live.pos live.full)

theorem diagrams_near (h : w ∈ states A T a)
    (many : 2 ≤ Fintype.card M) (level : 1 ≤ alpha * plain T.faces (anchors T a) w.1)
    (live : Live A T w.1 w.2.1.1 w.2.2)
    (hz : Tendsto z F (𝓝 w)) (ok : ∀ᶠ i in F, z i ∈ states A T a) :
    ∀ᶠ i in F, z i ∈ diagrams A T a := by
  have near := fixed_live_near h many live.pos live.full live.inner
    (h.clean_rods live.pos level) hz ok
  have safe := hz.eventually (Rods.genuine h level live.pos live.full).near
  filter_upwards [ok,near,safe] with i entry visible apart
  exact diagram_of_apart entry visible apart

theorem diagrams_around (h : w ∈ states A T a)
    (many : 2 ≤ Fintype.card M) (level : 1 ≤ alpha * plain T.faces (anchors T a) w.1)
    (live : Live A T w.1 w.2.1.1 w.2.2) :
    ∀ᶠ y in 𝓝 w, y ∈ states A T a → y ∈ diagrams A T a := by
  exact eventually_nhdsWithin_iff.mp (diagrams_near h many level live (z:=id)
    (F:=𝓝[states A T a] w) (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin)

theorem completion_around (h : w ∈ states A T a)
    (many : 2 ≤ Fintype.card M) (level : 1 ≤ alpha * plain T.faces (anchors T a) w.1)
    (live : Live A T w.1 w.2.1.1 w.2.2) :
    ∀ᶠ y in 𝓝 w, ∀ᶠ z in 𝓝 y, z ∈ states A T a → z ∈ completion A T a :=
  ((diagrams_around h many level live).mono
    (fun _ q k => diagrams_completion (q k))).eventually_nhds

end Oct.Bridge.Rooted
