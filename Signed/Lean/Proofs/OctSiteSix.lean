import OctSignedDisk
import OctSignedSix
import OctLatticeClassification

/-! Equality through the first six terminals, without a geometric hypothesis. -/
set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Extremal Oct.FixedType Oct.Motion.PlaneLift Finset
open scoped Classical
namespace Oct.Lattice.Assembly

variable {s : Finset Plane}

theorem Single.card (h : Single s) : s.card = 6 := by
  obtain ⟨b,rfl⟩ := h
  exact b.card

theorem Exact.of_signed (e : Exact s) (two : 2 ≤ s.card) (u : Uncut s)
    (r : SignedCase s.card) : Single s := by
  have many := e.many two
  obtain ⟨D,p,m,h⟩ := u.lift e (by omega)
  rw [←h.names]
  rw [←h.count] at r
  exact signed_to_disk (p:=fun i => (p i).pt) r h.polygon h.positive
    (by rw [h.count];omega) (h.clear e u (card_pos.mp (by omega))) (h.equality e).le

theorem first_classification (two : 2 ≤ s.card) (small : s.card ≤ 6) :
    Exact s ↔ Single s := by
  refine ⟨fun e => ?_,fun b => b.built.sufficient⟩
  have k := e.many two
  apply e.of_signed two (e.small (by omega))
  rw [show s.card = 6 by omega]
  exact signed_six

/-- A statement using only finite trees and the explicit six-point block. -/
theorem finite_first_classification (two : 2 ≤ s.card) (small : s.card ≤ 6)
    {M S : ℝ} (f : IsLeast {w | TreeCost dist s w} M)
    (g : IsLeast {w | ∃ u : Finset Plane, s ⊆ u ∧ TreeCost dist u w} S) :
    S/M = (7+Real.sqrt 2)/10 ↔ ∃ b : Block, b.sites = s := by
  rw [f.unique (terminal_minimum s),g.unique (Lattice.plane_minimum s),
    div_eq_iff ((terminal_positive s).mpr two).ne']
  exact first_classification two small

end Oct.Lattice.Assembly