import Bounds
open Std Lean.Grind
namespace Disk
set_option maxHeartbeats 2000000
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

def value (r : R) (x : Q) : R := (x.a : R) + (x.b : R) * r


theorem eval_neg (r : R) (x : Q) : value r x.neg = -value r x := by
  simp only [value,Q.neg]
  grind
theorem eval_sub (r : R) (x y : Q) : value r (x.sub y) = value r x - value r y := by
  simp only [value,Q.sub]
  grind

theorem eval_mul (r : R) (hr : r*r=2) (x y : Q) :
    value r (x.mul y) = value r x * value r y := by
  simp only [value,Q.mul]
  have v : (x.b:R)*r*((y.b:R)*r) = (x.b:R)*y.b*(r*r) := by grind
  rw [hr] at v
  grind

def eval (r s : R) (f : F) : R := value r f.a + value r f.b * s
theorem eval_opposite (r s : R) (f : F) : eval r s f.neg = -eval r s f := by
  simp only [eval,F.neg,eval_neg]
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
    (ok : x.nonneg = true) : 0 ≤ value r x := by
  unfold value
  unfold Q.nonneg at ok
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
      grind 
  next =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    have hm := mul_nonneg (nonneg_intCast_of_nonneg (R:=R) _ ok.1) hp
    have hc := ok.2
    have H := nonneg_intCast_of_nonneg (R:=R) (2*x.b*x.b-x.a*x.a) (by omega)
    have h := comparison ((x.b : R)*r) (x.a : R) hm (by rw [eq]; grind )
    grind


def Q.apart (x : Q) : Bool := x.a*x.a != 2*x.b*x.b

theorem value_ne (r : R) (hr : r*r=2) (x : Q) (h : x.apart = true) :
    value r x ≠ 0 := by
  intro he
  simp only [value] at he
  have hb : (x.a : R) = -(x.b : R) * r := by grind
  have heq : ((x.a*x.a-2*x.b*x.b : Int) : R) = 0 := by
    have h₁ : (x.a : R)*x.a = (x.b:R)*x.b*(r*r) := by rw [hb]; grind
    rw [hr] at h₁
    grind
  simp [Q.apart] at h
  have nh : 0 < x.a*x.a-2*x.b*x.b ∨ 0 < -(x.a*x.a-2*x.b*x.b) := by omega
  rcases nh with hh|hh
  · have hp := pos_intCast_of_pos (R:=R) _ hh
    grind
  · have hp := pos_intCast_of_pos (R:=R) _ hh
    grind

structure Atom where
  f : F
  strict : Bool
  deriving Repr

def weak (x : F) : Atom := ⟨x,false⟩
def strong (x : F) : Atom := ⟨x,true⟩
def Atom.holds (r s : R) (u : Atom) : Prop :=
  0 ≤ eval r s u.f ∧ (u.strict = true → 0 < eval r s u.f)

def clash (u v : Atom) : Bool :=
  u.f.b.nonneg && v.f.b.neg.nonneg &&
  let d := u.f.ev v.f
  d.nonneg && (d.apart || (u.strict && v.f.b.apart) || (v.strict && u.f.b.apart))


theorem clash_sound (r s : R) (hr : r*r=2) (hp : 0 ≤ r)
    {u v : Atom} (h : clash u v = true) (hu : Atom.holds r s u) (hv : Atom.holds r s v) :
    False := by
  simp only [clash, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨⟨p,q⟩,d,e⟩
  have pu := sign_correct r hr hp _ p
  have pv := sign_correct r hr hp _ q
  rw [eval_neg] at pv
  have gd := sign_correct r hr hp _ d
  have he : value r (u.f.ev v.f) =
      -( (-value r v.f.b)*eval r s u.f + value r u.f.b*eval r s v.f) := by
    rw [F.ev,eval_sub,eval_mul r hr,eval_mul r hr]
    simp only [eval]
    grind
  have cu := mul_nonneg pv hu.1
  have cv := mul_nonneg pu hv.1
  rcases e with (a|a)|a
  · have hh := value_ne r hr _ a
    grind
  · have hh := value_ne r hr _ a.2
    have m := mul_pos (show 0 < -value r v.f.b by grind) (hu.2 a.1)
    grind
  · have hh := value_ne r hr _ a.2
    have m := mul_pos (show 0 < value r u.f.b by grind) (hv.2 a.1)
    grind

end Disk
