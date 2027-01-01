import OctGuardLimit

/-! Classification of equality at every cardinality through ten.
The induction step is parametrized by a collision statement only at
the corresponding smaller cardinalities. -/
set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Extremal Oct.FixedType Oct.FixedType.Barrier
open Oct.Motion.PlaneLift Finset
open scoped Classical
namespace Oct.Lattice.Assembly

variable {s : Finset Plane}

theorem through_ten (two : 2 ≤ s.card) (small : s.card ≤ 10) :
    Exact s ↔ Single s := by
  refine ⟨fun e => ?_,fun b => b.built.sufficient⟩
  exact e.of_signed two (e.small small) (signed_through_ten (e.many two) small)

theorem strict_seven_to_ten (low : 7 ≤ s.card) (small : s.card ≤ 10) :
    (7+Real.sqrt 2)/10 < steiner dist s / terminalPrice s := by
  have two : 2 ≤ s.card := by omega
  rw [lt_div_iff₀ ((terminal_positive s).mpr two)]
  refine lt_of_le_of_ne (Oct.greatest.1 s) ?_
  intro e
  have c := ((through_ten two small).mp e.symm).card
  omega

theorem finite_through_ten (two : 2 ≤ s.card) (small : s.card ≤ 10)
    {M S : ℝ} (f : IsLeast {w | TreeCost dist s w} M)
    (g : IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ TreeCost dist u w} S) :
    S/M = (7+Real.sqrt 2)/10 ↔ ∃ b : Block, b.sites = s := by
  rw [f.unique (terminal_minimum s),g.unique (Lattice.plane_minimum s),
    div_eq_iff ((terminal_positive s).mpr two).ne']
  exact through_ten two small

theorem atomic_of_separation (hn : ∀ n ≥ 10, NoCollision n) : Atomic := by
  intro s two e u
  by_cases small : s.card ≤ 10
  · exact (through_ten two small).mp e
  have r : SignedCase s.card := by
    intro M J V dv fv dm dj fm fj T a p A t l Y many count h pos level
    have nc : NoCollision (Fintype.card M) := hn _ (by omega)
    exact (ban (by omega) nc (norm_limit h pos level)).elim
  exact e.of_signed two u r

end Oct.Lattice.Assembly