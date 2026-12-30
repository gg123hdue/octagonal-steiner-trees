import Core
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

def value (r : R) (x : Q) : R := (x.a : R) + (x.b : R) * r


theorem add_value (r : R) (x y : Q) : value r (plus x y) = value r x + value r y := by
  simp only [value, plus]
  grind
theorem q_value (r : R) (hr : r*r=2) (x : Q) : value r (mulQ x) = value r x * (r-1) := by
  simp only [value, mulQ]
  grind

theorem sub_value (r : R) (x y : Q) : value r (minus x y) = value r x - value r y := by
  simp only [value, minus]
  grind
theorem triple_value (r : R) (x : Q) : value r (triple x) = 3 * value r x := by
  simp only [value, triple]
  grind
theorem neg_value (r : R) (x : Q) : value r (opp x) = - value r x := by
  simp only [value, opp]
  grind
theorem obj_value (r : R) : value r ⟨60,8⟩ = 60 + 8*r := by
  simp only [value]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem comparison (a b : R) (hp : 0 ≤ a) (hc : b*b ≤ a*a) : 0 ≤ a+b := by
  apply Classical.byContradiction
  intro h
  have h₁ : a < -b := by grind
  have h₂ : 0 < -b := by grind
  have h₃ := mul_lt_mul_of_pos_left h₁ h₂
  have h₄ := mul_le_mul_of_nonneg_right (show a ≤ -b by grind) hp
  grind

theorem sign_correct (r : R) (hr : r*r=2) (hp : 0 ≤ r) (x : Q)
    (ok : nonneg x = true) : 0 ≤ value r x := by
  unfold value
  unfold nonneg at ok
  have eq : ((x.b : R) * r)*((x.b : R)*r) = 2 * (x.b : R) * (x.b : R) := by
    calc
      _ = (r*r) * (x.b : R) * (x.b : R) := by grind
      _ = _ := by rw [hr]
  split at ok
  next ha =>
    have h := nonneg_intCast_of_nonneg (R:=R) _ ha
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with hb | hc
    · have hm := mul_nonneg (nonneg_intCast_of_nonneg (R:=R) _ hb) hp
      grind
    · apply comparison _ _ h
      have H := nonneg_intCast_of_nonneg (R:=R) (x.a*x.a-2*x.b*x.b) (by omega)
      rw [eq]
      grind +verbose
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    have hm := mul_nonneg (nonneg_intCast_of_nonneg (R:=R) _ ok.1) hp
    have hc := ok.2
    have H := nonneg_intCast_of_nonneg (R:=R) (2*x.b*x.b-x.a*x.a) (by omega)
    have h := comparison ((x.b : R)*r) (x.a : R) hm (by rw [eq]; grind +verbose)
    grind

end Four
