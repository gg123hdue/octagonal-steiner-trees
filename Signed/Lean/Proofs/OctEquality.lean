import OctGermRule
import BridgeGuardSector

/-! Complete classification in the ordinary octagonal plane. All
contacts, including weak limits with colliding developments, are
handled before the induction on the number of terminals. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct
open Marked MST Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift
open FixedType.Barrier Bridge.Rooted
open scoped Classical

theorem guarded_patch : Patched := by
  intro M J V dv fv fm fj T A a p t l g m e j u v w entry level shield k
  obtain ⟨b,_⟩ := Pivot.sector entry level k (rim T a) (rim_sides T a) shield
    (show (0:ℝ) < 1 from zero_lt_one)
  exact ⟨b⟩

theorem no_marked_collision (n : ℕ) : NoCollision n :=
  SectorRule.induction (Patched.rule guarded_patch) n

theorem irreducible : Atomic := SectorRule.atomic (Patched.rule guarded_patch)

theorem equality {s : Finset Plane} (two : 2 ≤ s.card) :
    steiner dist s / terminalPrice s = (7+Real.sqrt 2)/10 ↔ Built s := by
  rw [div_eq_iff ((terminal_positive s).mpr two).ne']
  exact irreducible.characterization two

theorem finite_equality {s : Finset Plane} (two : 2 ≤ s.card)
    {M S : ℝ} (f : IsLeast {w | TreeCost dist s w} M)
    (g : IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ TreeCost dist u w} S) :
    S/M = (7+Real.sqrt 2)/10 ↔ ∃ A P, Layout s A P := by
  rw [f.unique (terminal_minimum s),g.unique (Lattice.plane_minimum s)]
  exact equality two

theorem spectrum (U : Multiset ℝ) :
    Occurs U ↔ U ≠ 0 ∧ (∀ t ∈ U, 0 < t) ∧ ∀ t ∈ U, 5 ∣ U.count t :=
  irreducible.spectrum_iff U

theorem sizes (m : ℕ) :
    (∃ s : Finset Plane, 2 ≤ s.card ∧ Exact s ∧ s.card = m) ↔
      ∃ n : ℕ, 0 < n ∧ m = 5*n + 1 :=
  irreducible.sizes_iff m

theorem strict_of_size {s : Finset Plane} (two : 2 ≤ s.card)
    (miss : ¬ ∃ n : ℕ, 0 < n ∧ s.card = 5*n + 1) :
    (7+Real.sqrt 2)/10 < steiner dist s / terminalPrice s := by
  rw [lt_div_iff₀ ((terminal_positive s).mpr two)]
  refine lt_of_le_of_ne (Oct.greatest.1 s) ?_
  exact fun e => miss ((sizes s.card).mp ⟨s,two,e.symm,rfl⟩)

end Oct
