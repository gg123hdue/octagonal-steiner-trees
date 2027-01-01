import OctLatticeGeometry
import OctSymmetric

/-!
The symmetric forest bound, with reflection of forces and common parameter.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Finset
variable {ι : Type*} [DecidableEq ι] {D y : ι → ι → ℝ} {b : ℝ}

/-- The symmetric pressure is split evenly for this one use of the
directed representation. This does not alter any physical force. -/
def charges (h : Pressure.Forest D b y) (hb : b ≤ (7+r)/10) : Charges ι where
  z := fun e => y e.1 e.2 / 2
  nonneg := fun e => div_nonneg (h.nonneg _ _) (by norm_num)
  diagonal := by
    intro x
    have he : y x x = 0 := by
      by_contra hh
      exact (h.support _ _ hh).1 rfl
    simp [he]
  forest := by
    intro U
    rw [sum_product]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    have hm := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (U.card-1))
    linarith only [hm,h.cap U]

theorem charges_eq (h : Pressure.Forest D b y) (hb : b ≤ (7+r)/10) (i j : ι) :
    (charges h hb).y i j = y i j := by
  change y i j / 2 + y j i / 2 = y i j
  rw [h.comm j i]
  ring

theorem reflect_dot (ε : Bool) (x y : ℝ × ℝ) :
    dot (reflect ε x) (reflect ε y) = dot x y := by
  cases ε <;> simp [reflect,mirror,dot,add_comm]

theorem Supports.reflected {v f : ℝ × ℝ} (h : Supports v f) (ε : Bool) :
    Supports (reflect ε v) (reflect ε f) := by
  refine ⟨by rw [reflect_dot,N_reflect,h.1],?_⟩
  intro w
  have he := h.2 (reflect ε w)
  rw [← reflect_dot ε,reflect_twice,N_reflect] at he
  exact he

def swapPhase (ε : Bool) (t : ℝ) := if ε then 2-r-t else t
def swapIndex (ε : Bool) (i : Fin 3) := if ε then flipColour i else i

theorem swapPhase_bounds {t : ℝ} (ht : q^2 ≤ t ∧ t ≤ q) (ε : Bool) :
    q^2 ≤ swapPhase ε t ∧ swapPhase ε t ≤ q := by
  cases ε
  · exact ht
  · exact mirror_bounds ht

theorem reflect_signed (ε b : Bool) (v : ℝ × ℝ) :
    reflect ε (signed b v) = signed b (reflect ε v) := by
  cases ε <;> cases b <;> simp [reflect,signed,mirror]

theorem reflect_pure (ε b : Bool) (i : Fin 3) :
    reflect ε (signed b (pureRay i)) = signed b (pureRay (swapIndex ε i)) := by
  rw [reflect_signed]
  cases ε <;> simp [reflect,swapIndex,mirror_ray]

theorem reflect_support (ε b : Bool) (i : Fin 3) (t : ℝ) :
    reflect ε (Bridge.support r t (direction b i)).val =
      signed b (force (swapPhase ε t) (swapIndex ε i)) := by
  rw [force_direction,reflect_signed]
  cases ε <;> simp [reflect,swapPhase,swapIndex,mirror_force]

theorem reflect_smul (ε : Bool) (a : ℝ) (x : ℝ × ℝ) :
    reflect ε (a • x) = a • reflect ε x := by
  cases ε <;> simp [reflect,mirror]

theorem reflect_sum (ε : Bool) {α : Type*} (s : Finset α) (f : α → ℝ × ℝ) :
    reflect ε (∑ i ∈ s, f i) = ∑ i ∈ s, reflect ε (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ε <;> simp [reflect,mirror]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    cases ε <;> simp [reflect,mirror,add_comm]

end
end Oct.Lattice
