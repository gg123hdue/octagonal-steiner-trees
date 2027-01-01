import MarkedMinimum
import Mathlib.Topology.Connected.HausdorffMeasure

/-!
Passage from a list of edges to a compact continuum. Costs are measured
using the ambient metric, without assuming a convex ambient space. Edges may
repeat or collapse, and the input list may contain irrelevant components.
-/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked.Haus
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A choice of a compact arc between each pair with the right length
upper bound. Neither injectivity nor coherence of parametrizations is used. -/
structure Segments (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] where
  join : X → X → Set X
  left : ∀ x y, x ∈ join x y
  right : ∀ x y, y ∈ join x y
  compact : ∀ x y, IsCompact (join x y)
  connected : ∀ x y, IsPreconnected (join x y)
  bill : ∀ x y, μH[1] (join x y) ≤ ENNReal.ofReal (dist x y)

namespace Segments
variable (S : Segments X) {K : List (X × X)} {x y : X} {s : Finset X}

def trace (K : List (X × X)) : Set X := {z | ∃ e ∈ K, z ∈ S.join e.1 e.2}

theorem subset {e : X × X} (he : e ∈ K) : S.join e.1 e.2 ⊆ S.trace K :=
  fun _ hz => ⟨e,he,hz⟩

@[simp] theorem nil : S.trace [] = ∅ := by ext; simp [trace]

theorem step (e : X × X) (K : List (X × X)) :
    S.trace (e::K) = S.join e.1 e.2 ∪ S.trace K := by
  ext z
  simp [trace]

theorem trace_compact (K : List (X × X)) : IsCompact (S.trace K) := by
  induction K with
  | nil => rw [S.nil]; exact isCompact_empty
  | cons e K ih => rw [S.step]; exact (S.compact _ _).union ih

theorem trace_bill (K : List (X × X)) : μH[1] (S.trace K) ≤ ENNReal.ofReal (weight dist K) := by
  induction K with
  | nil => rw [S.nil,measure_empty]; exact bot_le
  | cons e K ih =>
    have g : Travel (dist : X → X → ℝ) :=
      ⟨dist_self,dist_comm,fun _ _ => dist_nonneg,dist_triangle⟩
    have nn := g.nonneg K
    rw [S.step,weight_cons,ENNReal.ofReal_add dist_nonneg nn]
    exact (measure_union_le _ _).trans (add_le_add (S.bill _ _) ih)

/-- Graph connectivity forces equality of the ambient connected components. -/
theorem linked (h : Linked K x y) :
    connectedComponentIn (S.trace K) x = connectedComponentIn (S.trace K) y := by
  apply (h (fun z => connectedComponentIn (S.trace K) x =
    connectedComponentIn (S.trace K) z) ?_).mp rfl
  intro e he
  have q := (S.connected e.1 e.2).subset_connectedComponentIn
    (S.left _ _) (S.subset he) (S.right _ _)
  rw [connectedComponentIn_eq q]

/-- If all listed nodes are connected, the entire union is preconnected. -/
theorem trace_preconnected [DecidableEq X] (h : Network (nodes K) K) :
    IsPreconnected (S.trace K) := by
  rcases K with _|⟨a,K⟩
  · rw [S.nil]
    exact isPreconnected_empty
  have ha := (touches a (show a ∈ a::K by simp)).1
  have eq : S.trace (a::K) = connectedComponentIn (S.trace (a::K)) a.1 := by
    refine Set.Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    rintro z ⟨e,he,hz⟩
    rw [S.linked (h _ ha _ (touches e he).1)]
    exact (S.connected _ _).subset_connectedComponentIn (S.left _ _) (S.subset he) hz
  rw [eq]
  exact isPreconnected_connectedComponentIn

omit [MeasurableSpace X] [BorelSpace X] in
private theorem component_compact {C : Set X} (h : IsCompact C) (hx : x ∈ C) :
    IsCompact (connectedComponentIn C x) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp h
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtypeVal

include S in
theorem continuum [Nonempty X] (h : Network s K) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ ↑s ⊆ C ∧
      μH[1] C ≤ ENNReal.ofReal (weight dist K) := by
  obtain ⟨r,hr⟩ : ∃ r, ∀ x ∈ s, Linked K r x := by
    rcases s.eq_empty_or_nonempty with rfl|⟨r,hr⟩
    · exact ⟨Classical.arbitrary X,by simp⟩
    exact ⟨r,h r hr⟩
  let L := (r,r)::K
  have mem : r ∈ S.trace L := ⟨(r,r),by simp [L],S.left _ _⟩
  refine ⟨_,component_compact (S.trace_compact L) mem, isConnected_connectedComponentIn_iff.mpr mem,
    ?_,(measure_mono (connectedComponentIn_subset _ _)).trans ?_⟩
  · intro x hx
    have lk : Linked L r x := (hr x hx).mono fun _ he => List.mem_cons_of_mem _ he
    have same := S.linked lk
    have hm : x ∈ S.trace L := connectedComponentIn_nonempty_iff.mp
      ⟨r,same ▸ mem_connectedComponentIn mem⟩
    rw [same]
    exact mem_connectedComponentIn hm
  simpa only [L,weight_cons,dist_self,zero_add] using S.trace_bill L

end Segments
end Oct.Marked.Haus
