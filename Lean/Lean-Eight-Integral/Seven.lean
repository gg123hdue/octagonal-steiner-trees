import Arith
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/- Ordered seven-tuples and octagonal linear forms.
   Every row of base8 and lift8 below is scaled by D = 328440. -/
structure Seven (T : Type) where
  a : T
  b : T
  c : T
  d : T
  e : T
  f : T
  g : T

def scal (x y : Seven R) : R :=
  x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d + x.e*y.e + x.f*y.f + x.g*y.g

def spell (r : R) (v : Seven Q) : Seven R :=
  ⟨value r v.a,value r v.b,value r v.c,value r v.d,value r v.e,value r v.f,value r v.g⟩

def face8 (r : R) (v : Seven Q) (x : Seven R) : R :=
  scal (spell r v) x

def y8 (r : R) : Seven R :=
  ⟨12+4*r, 30-r, 38-r, 38-r, 38-r, 57-2*r, 57-2*r⟩

def rate8 (r : R) := 165877-61904*r

def residual8 (r l s : R) := rate8 r*l - 78319*s

/-- Cross products with the peak ray. Equivalently x is Y scaled by
    the ratio of the plane cost s to (306+103*r)/2 in an ordered field. -/
def PeakLine (r : R) (x : Seven R) (s : R) : Prop :=
  let t := 306+103*r
  t*x.a = 2*(12+4*r)*s ∧ t*x.b = 2*(30-r)*s ∧ t*x.c = 2*(38-r)*s ∧
  t*x.d = 2*(38-r)*s ∧ t*x.e = 2*(38-r)*s ∧
  t*x.f = 2*(57-2*r)*s ∧ t*x.g = 2*(57-2*r)*s
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def InCone (x : Seven R) : Prop :=
  0 ≤ x.a ∧ x.a ≤ x.b ∧ x.b ≤ x.c ∧ x.c ≤ x.d ∧ x.d ≤ x.e ∧ x.e ≤ x.f ∧ x.f ≤ x.g

def Weak (x : Seven R) : Prop :=
  0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d ∧ 0 ≤ x.e ∧ 0 ≤ x.f ∧ 0 ≤ x.g

def Strong (x : Seven R) : Prop :=
  0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d ∧ 0 < x.e ∧ 0 < x.f ∧ 0 < x.g

def Vanish (x : Seven R) : Prop :=
  x.a=0 ∧ x.b=0 ∧ x.c=0 ∧ x.d=0 ∧ x.e=0 ∧ x.f=0 ∧ x.g=0

def positiveTest (z : Q) := nonneg ⟨1000000*z.a - 1,1000000*z.b⟩

theorem positiveTest_sound (r : R) (hr : r*r=2) (hp : 0 ≤ r) (z : Q)
    (h : positiveTest z = true) : 0 < value r z := by
  have p := sign_correct r hr hp _ h
  simp only [value] at p ⊢
  grind

theorem rate_gap (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    78319 < rate8 r := by
  have p := positiveTest_sound r hr hp ⟨87558,-61904⟩ (by decide +kernel)
  simp only [value] at p
  unfold rate8
  grind

theorem weighted_entry (a b : R) (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ a*b ∧ (a*b = 0 → b=0) := by
  refine ⟨mul_nonneg (by grind) hb,?_⟩
  intro eq
  apply Classical.byContradiction
  intro hn
  have hc := mul_lt_mul_of_pos_left (show 0 < b by grind) ha
  grind

theorem weighted_slack {x y : Seven R} (hx : Strong x) (hy : Weak y) :
    0 ≤ scal x y ∧ (scal x y = 0 → Vanish y) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := hx
  obtain ⟨i,j,k,l,m,n,o⟩ := hy
  have p₁ := weighted_entry _ _ a i
  have p₂ := weighted_entry _ _ b j
  have p₃ := weighted_entry _ _ c k
  have p₄ := weighted_entry _ _ d l
  have p₅ := weighted_entry _ _ e m
  have p₆ := weighted_entry _ _ f n
  have p₇ := weighted_entry _ _ g o
  unfold scal Vanish
  grind

end Four
