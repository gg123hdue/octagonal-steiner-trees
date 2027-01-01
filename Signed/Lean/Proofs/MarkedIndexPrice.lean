import MarkedBill

/-! Pull a bottleneck array back to the terminal index set, allowing
repeated indices at a weak limit. The merger sum detects every strict
increase even after identifications. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Extremal Oct.MST
variable {I X Y : Type} [DecidableEq I] [DecidableEq X] [DecidableEq Y]
  {B : X → X → ℝ} {C : Y → Y → ℝ}

def pulled (B : X → X → ℝ) (a : I → X) (i j : I) := B (a i) (a j)

omit [DecidableEq I] [DecidableEq X] in
theorem pull_ultra (g : Ultra B) (a : I → X) : Ultra (pulled B a) :=
  ⟨fun _ => g.self _,fun _ _ => g.symm _ _,fun _ _ _ => g.tri _ _ _,fun _ _ => g.nonneg _ _⟩

theorem pull_mass (g : Ultra B) (a : I → X) (S : Finset I) :
    mass B (S.image a) = mass (pulled B a) S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S _ ih =>
    rw [image_insert,mass_insert g,mass_insert (pull_ultra g a),ih]
    congr 1
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨u,hu,eq⟩ := fee_eq (pulled B a) ne x
    obtain ⟨v,hv,eq'⟩ := fee_eq B (ne.image a) (a x)
    refine le_antisymm ?_ ?_
    · rw [eq]
      exact fee_le B (mem_image_of_mem _ hu) _
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    rw [eq']
    exact fee_le _ hw _

theorem index_price (g : Ultra B) (k : Ultra C) (a : I → X) (b : I → Y) (S : Finset I)
    (track : ∀ i j, B (a i) (a j) ≤ C (b i) (b j)) :
    mass B (S.image a) ≤ mass C (S.image b) := by
  rw [pull_mass g,pull_mass k]
  simpa using mass_map (pull_ultra k b) (pull_ultra g a) id S
    (fun i _ j _ => track i j)

theorem index_eq (g : Ultra B) (k : Ultra C) (a : I → X) (b : I → Y) (S : Finset I)
    (track : ∀ i j, B (a i) (a j) ≤ C (b i) (b j))
    (back : mass C (S.image b) ≤ mass B (S.image a))
    (i j : I) (hi : i ∈ S) (hj : j ∈ S) :
    B (a i) (a j) = C (b i) (b j) := by
  rw [pull_mass g,pull_mass k] at back
  exact (track i j).eq_of_not_lt (fun lt => (mass_strict (pull_ultra g a) (pull_ultra k b)
    (fun _ _ _ _ => track _ _) hi hj lt).not_ge back)

end Oct.Marked
