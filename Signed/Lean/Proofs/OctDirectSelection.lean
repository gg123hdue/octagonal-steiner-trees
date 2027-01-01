import OctDirectFull
import OctDirectExclude
import OctEquality

/-! The full planar selection theorem. A secondary minimizer is selected
among all networks with the given primary price. No assumptions on an
auxiliary combinatorial family, its closedness or the order of rotations. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Marked Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net}

open Assembly

def Full (s : Finset Plane) (K : Net) :=
  ∀ x ∈ s, (neighbours K x).card = 1

def Cross (s : Finset Plane) (K : Net) : Prop :=
  ∃ x ∈ nodes K, x ∉ s ∧ (neighbours K x).card = 4 ∧ neighbours K x = s ∧
    nodes K = insert x s ∧
    ∃ T : V → V, Move T ∧
      (fun i => T (armDir x i)) '' (s : Set Plane) = {(1,0),(0,1),(-1,0),(0,-1)}

theorem secondary_selection (many : 3 ≤ s.card)
    (h : Pruned s K) (leaves : Full s K) :
    Cross s K ∨ FullPlacement s K := by
  rcases pruned_full many h leaves
      (fun x _ _ => h.toLive.degree_max x)
      (fun _ _ _ card => h.isolated card) with alt|done
  · obtain ⟨x,hx,out,card,sites,nodesEq⟩ := alt
    have k := degree_four (fun _ hi _ hj ne => (h.toLive.star x).compatible hi hj ne) card
    rw [sites] at k
    exact .inl ⟨x,hx,out,card,sites,nodesEq,k⟩
  · exact .inr done

theorem equality_selection (two : 2 ≤ s.card) (attain : Exact s)
    (h : Pruned s K) (leaves : Full s K) : FullPlacement s K := by
  have six := attain.many two
  rcases secondary_selection (by omega) h leaves with ⟨x,_,_,deg,sites,_⟩|done
  · rw [sites] at deg
    omega
  exact done

theorem selected_or_split (two : 2 ≤ s.card) (attain : Exact s) :
    ∃ K, Pruned s K ∧
      ((∃ x ∈ s, 2 ≤ (neighbours K x).card) ∨ FullPlacement s K) := by
  obtain ⟨W,k⟩ := pruned_choice two
  refine ⟨W,k,?_⟩
  by_cases hit : ∃ x ∈ s, 2 ≤ (neighbours W x).card
  · exact .inl hit
  push Not at hit
  right
  refine equality_selection two attain k ?_
  intro x hx
  have lt := hit x hx
  have hn := k.toLive.marks two hx
  obtain ⟨⟨a,b⟩,he,e⟩ := mem_nodes.mp hn
  have pos : (neighbours W x).Nonempty := by
    rcases e with rfl | rfl
    · exact ⟨b,mem_neighbours.mpr (.inl he)⟩
    · exact ⟨a,mem_neighbours.mpr (.inr he)⟩
  have := card_pos.mpr pos
  omega

end Oct.Direct

#print axioms Oct.Direct.secondary_selection
#print axioms Oct.Direct.equality_selection
#print axioms Oct.Direct.selected_or_split
