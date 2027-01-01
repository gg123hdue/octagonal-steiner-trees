import MarkedHausTrace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.SpecificLimits.Basic

/-! Follow an open cover from an existing network. Each fresh
cell is charged only once. A return to an old cell starts the
extension again at that cell's witness. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked.Haus
open MeasureTheory Metric Finset
open scoped ENNReal NNReal

variable {X : Type*} {U : ℕ → Set X} {B F : Finset ℕ} {r x y : X}

inductive Access (U : ℕ → Set X) (B : Finset ℕ) (r : X) : Finset ℕ → X → Prop
  | root : Access U B r B r
  | old {x : X} (i : ℕ) (a : i ∈ B) (b : x ∈ U i) : Access U B r B x
  | step {F : Finset ℕ} {x y : X} (h : Access U B r F x) (i : ℕ) (new : i ∉ F) (a : x ∈ U i) (b : y ∈ U i) :
      Access U B r (insert i F) y

def Available (U : ℕ → Set X) (B : Finset ℕ) (r : X) (x : X) :=
  ∃ F, Access U B r F x

theorem Access.restart (k : Access U B r F x) {i : ℕ}
    (already : i ∈ F) (hy : y ∈ U i) : Available U B r y := by
  induction k with
  | root => exact ⟨_,.old i already hy⟩
  | old => exact ⟨_,.old i already hy⟩
  | step h j new a _ ih =>
    rcases mem_insert.mp already with rfl|w
    · exact ⟨_,.step h _ new a hy⟩
    exact ih w

theorem Available.same (k : Available U B r x) {i : ℕ}
    (hx : x ∈ U i) (hy : y ∈ U i) : Available U B r y := by
  obtain ⟨F,d⟩ := k
  by_cases old : i ∈ F
  · exact d.restart old hy
  exact ⟨_,.step d i old hx hy⟩

theorem available {C : Set X} [TopologicalSpace X] (h : IsPreconnected C)
    (o : ∀ i, IsOpen (U i)) (c : C ⊆ ⋃ i, U i) (hr : r ∈ C) (hx : x ∈ C)
    (B : Finset ℕ) : Available U B r x := by
  let W := {i | ∃ y ∈ U i, Available U B r y}
  by_contra bad
  obtain ⟨i,a⟩ := Set.mem_iUnion.mp (c hr)
  obtain ⟨j,b⟩ := Set.mem_iUnion.mp (c hx)
  have f : i ∈ W := ⟨_,a,_,Access.root⟩
  have g : j ∉ W := by
    rintro ⟨_,e,s⟩
    exact bad (s.same e b)
  have cv : C ⊆ (⋃ i ∈ W, U i) ∪ (⋃ i ∈ Wᶜ, U i) := by
    intro y hy
    obtain ⟨k,t⟩ := Set.mem_iUnion.mp (c hy)
    by_cases d : k ∈ W
    · exact .inl (Set.mem_iUnion₂_of_mem d t)
    exact .inr (Set.mem_iUnion₂_of_mem (show k ∈ Wᶜ from d) t)
  obtain ⟨z,_,u,v⟩ := h _ _ (isOpen_biUnion (fun i _ => o i))
    (isOpen_biUnion (fun i _ => o i)) cv
    ⟨r,hr,Set.mem_iUnion₂_of_mem f a⟩
    ⟨x,hx,Set.mem_iUnion₂_of_mem (show j ∈ Wᶜ from g) b⟩
  obtain ⟨m,em,l⟩ := Set.mem_iUnion₂.mp u
  obtain ⟨n,en,t⟩ := Set.mem_iUnion₂.mp v
  obtain ⟨_,k,d⟩ := em
  exact en ⟨z,t,d.same k l⟩

end Oct.Marked.Haus
