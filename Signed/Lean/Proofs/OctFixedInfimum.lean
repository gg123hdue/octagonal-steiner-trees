import OctPadding
import OctLatticePaths

/-! A sharp infimum at every fixed cardinality from six on,
and an independent description of precisely when it is attained. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct
open Marked MST Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal

def ratiosAt (n : ℕ) : Set ℝ :=
  {z | ∃ s : Finset Plane, 2 ≤ s.card ∧ s.card = n ∧ steiner dist s / terminalPrice s = z}

theorem fixed_infimum {n : ℕ} (big : 6 ≤ n) :
    IsGLB (ratiosAt n) ((7+Real.sqrt 2)/10) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨s,two,_,rfl⟩
    exact sharp.2 ⟨s,two,rfl⟩
  intro q h
  by_contra! gt
  have t : 2 ≤ Six.terminals.card := by rw [Six.card];decide
  obtain ⟨C,_,m,sub,opt⟩ := compact_attains Six.terminals
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Six.terminals.card from by omega)
  have value : steiner dist Six.terminals / terminalPrice Six.terminals < q := by
    convert gt using 1
    rw [Six.price,Oct.six.2.2]
    ring
  obtain ⟨s,hn,_,_,_,_,better⟩ := Density.ratio_pad t m sub opt hx value zero_lt_one
    (show Six.terminals.card ≤ n by rw [Six.card];exact big)
  exact (h (show steiner dist s / terminalPrice s ∈ ratiosAt n from
    ⟨s,by omega,hn,rfl⟩)).not_gt better

theorem fixed_attainment (n : ℕ) :
    (7+Real.sqrt 2)/10 ∈ ratiosAt n ↔ ∃ k : ℕ, 0 < k ∧ n = 5*k+1 := by
  rw [← sizes]
  constructor
  · rintro ⟨s,two,hn,r⟩
    exact ⟨s,two,((equality two).mp r).sufficient,hn⟩
  rintro ⟨s,two,eq,hn⟩
  exact ⟨s,two,hn,(equality two).mpr (irreducible.build two eq)⟩

theorem fixed_nonattainment {n : ℕ} (big : 6 ≤ n)
    (miss : ¬ ∃ k : ℕ, 0 < k ∧ n = 5*k+1) : ¬ ∃ z, IsLeast (ratiosAt n) z := by
  rintro ⟨z,h⟩
  have w := h.isGLB.unique (fixed_infimum big)
  exact miss ((fixed_attainment _).mp (w ▸ h.1))

end Oct
