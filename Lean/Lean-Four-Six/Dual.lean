import Arith
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

def proj (r x y : R) (k : Nat) : R :=
  let q := r-1
  match k with
  | 0 => x + q*y
  | 1 => q*x + y
  | 2 => -q*x + y
  | 3 => -x + q*y
  | 4 => -x - q*y
  | 5 => -q*x - y
  | 6 => q*x - y
  | _ => x - q*y

def pay (r : R) (f : Pt) (x y : R) := value r f.x * x + value r f.y * y

theorem force_value (r : R) (hr : r*r = 2) (z : Q) (x y : R) (i : Nat) :
    pay r (force z i) x y = value r z * proj r x y i := by
  unfold pay force proj
  dsimp only
  split <;> simp only [neg_value, q_value r hr] <;> grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def Bound (r x y l : R) : Prop := ∀ i : Fin 8, proj r x y i.val ≤ l
def Cost (r x y l : R) : Prop := Bound r x y l ∧ ∃ i : Fin 8, proj r x y i.val = l

theorem within_value (r : R) (hr : r*r = 2) (hp : 0 ≤ r) (d x : Q)
    (h : within d x = true) : -value r d ≤ value r x ∧ value r x ≤ value r d := by
  rw [within, Bool.and_eq_true] at h
  have a := sign_correct r hr hp _ h.1
  have b := sign_correct r hr hp _ h.2
  rw [sub_value] at a
  rw [add_value] at b
  grind

theorem east (a b x y r l : R) (h₁ : a ≤ 28) (h₂ : a+b ≤ 28*r)
    (h₃ : 0 ≤ y) (h₄ : y ≤ x) (h₅ : x + (r-1)*y ≤ l) : a*x + b*y ≤ 28*l := by
  have h := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x-y by grind)
  have k := mul_le_mul_of_nonneg_right h₂ h₃
  grind

theorem octBound (a b x y r l : R)
    (ha : -28 ≤ a ∧ a ≤ 28) (hb : -28 ≤ b ∧ b ≤ 28)
    (hp : -(28*r) ≤ a+b ∧ a+b ≤ 28*r) (hm : -(28*r) ≤ a-b ∧ a-b ≤ 28*r)
    (cost : Bound r x y l) : a*x+b*y ≤ 28*l := by
  by_cases s0 : 0 ≤ y ∧ y ≤ x
  · have p := cost 0
    change proj r _ _ 0 ≤ l at p
    simp only [proj] at p
    have d := east a b x y r l (by grind) (by grind) s0.1 s0.2 (by grind)
    grind
  by_cases s1 : 0 ≤ x ∧ x ≤ y
  · have p := cost 1
    change proj r _ _ 1 ≤ l at p
    simp only [proj] at p
    have d := east b a y x r l (by grind) (by grind) s1.1 s1.2 (by grind)
    grind
  by_cases s2 : 0 ≤ (-x) ∧ (-x) ≤ y
  · have p := cost 2
    change proj r _ _ 2 ≤ l at p
    simp only [proj] at p
    have d := east b (-a) y (-x) r l (by grind) (by grind) s2.1 s2.2 (by grind)
    grind
  by_cases s3 : 0 ≤ y ∧ y ≤ (-x)
  · have p := cost 3
    change proj r _ _ 3 ≤ l at p
    simp only [proj] at p
    have d := east (-a) b (-x) y r l (by grind) (by grind) s3.1 s3.2 (by grind)
    grind
  by_cases s4 : 0 ≤ (-y) ∧ (-y) ≤ (-x)
  · have p := cost 4
    change proj r _ _ 4 ≤ l at p
    simp only [proj] at p
    have d := east (-a) (-b) (-x) (-y) r l (by grind) (by grind) s4.1 s4.2 (by grind)
    grind
  by_cases s5 : 0 ≤ (-x) ∧ (-x) ≤ (-y)
  · have p := cost 5
    change proj r _ _ 5 ≤ l at p
    simp only [proj] at p
    have d := east (-b) (-a) (-y) (-x) r l (by grind) (by grind) s5.1 s5.2 (by grind)
    grind
  by_cases s6 : 0 ≤ x ∧ x ≤ (-y)
  · have p := cost 6
    change proj r _ _ 6 ≤ l at p
    simp only [proj] at p
    have d := east (-b) a (-y) x r l (by grind) (by grind) s6.1 s6.2 (by grind)
    grind
  by_cases s7 : 0 ≤ (-y) ∧ (-y) ≤ x
  · have p := cost 7
    change proj r _ _ 7 ≤ l at p
    simp only [proj] at p
    have d := east a (-b) x (-y) r l (by grind) (by grind) s7.1 s7.2 (by grind)
    grind
  grind

theorem pay_le (r : R) (hr : r*r = 2) (hr0 : 0 ≤ r) (f : Pt)
    (good : dualUnit f = true) (x y l : R) (cost : Bound r x y l) :
    pay r f x y ≤ 28*l := by
  simp only [dualUnit, Bool.and_eq_true] at good
  have u := within_value r hr hr0 _ _ good.1.1.1
  have v := within_value r hr hr0 _ _ good.1.1.2
  have p := within_value r hr hr0 _ _ good.1.2
  have m := within_value r hr hr0 _ _ good.2
  have i : value r ⟨28,0⟩ = 28 := by simp only [value]; grind
  have j : value r ⟨0,28⟩ = 28*r := by simp only [value]; grind
  rw [i] at u v
  rw [j,add_value] at p
  rw [j,sub_value] at m
  exact octBound _ _ _ _ _ _ u v p m cost

end Four
