/- Four-site lower certificate for the regular octagonal norm.
   Scale all six weights by 28.  The integer pair (a,b) denotes
   a + b√2, with no rounding at any step. -/
import Std

namespace Four

structure Q where
  a : Int
  b : Int
  deriving Repr

def plus (x y : Q) : Q := ⟨x.a+y.a, x.b+y.b⟩
def minus (x y : Q) : Q := ⟨x.a-y.a, x.b-y.b⟩
def opp (x : Q) : Q := ⟨-x.a, -x.b⟩
def triple (x : Q) : Q := ⟨3*x.a, 3*x.b⟩
def mulQ (x : Q) : Q := ⟨2*x.b-x.a, x.a-x.b⟩
def nonneg (x : Q) : Bool :=
  if x.a ≥ 0 then x.b ≥ 0 || x.a*x.a ≥ 2*x.b*x.b
  else x.b ≥ 0 && 2*x.b*x.b ≥ x.a*x.a

structure Pt where
  x : Q
  y : Q

def add (x y : Pt) : Pt := ⟨plus x.x y.x, plus x.y y.y⟩
def sub (x y : Pt) : Pt := ⟨minus x.x y.x, minus x.y y.y⟩
def force (w : Q) (k : Nat) : Pt :=
  let q := mulQ w
  match k with
  | 0 => ⟨w,q⟩
  | 1 => ⟨q,w⟩
  | 2 => ⟨opp q,w⟩
  | 3 => ⟨opp w,q⟩
  | 4 => ⟨opp w,opp q⟩
  | 5 => ⟨opp q,opp w⟩
  | 6 => ⟨q,opp w⟩
  | _ => ⟨w,opp q⟩

def within (d x : Q) : Bool := nonneg (minus d x) && nonneg (plus d x)
def dualUnit (v : Pt) : Bool :=
  within ⟨28,0⟩ v.x && within ⟨28,0⟩ v.y &&
  within ⟨0,28⟩ (plus v.x v.y) && within ⟨0,28⟩ (minus v.x v.y)

-- Order of coefficients is 01, 02, 03, 12, 13, 23.
structure Weights where
  a : Q
  b : Q
  c : Q
  d : Q
  e : Q
  f : Q

def total (u v w : Q) : Q := plus (plus u v) w
def edge (s x : Q) : Bool := nonneg x && nonneg (minus s (triple x))
def vertex (s x y z : Q) : Bool := nonneg (minus (triple (total x y z)) s)

def admissible (w : Weights) : Bool :=
  let s := plus (total w.a w.b w.c) (total w.d w.e w.f)
  nonneg (minus s ⟨60,8⟩) &&
  edge s w.a && edge s w.b && edge s w.c &&
  edge s w.d && edge s w.e && edge s w.f &&
  vertex s w.a w.b w.c && vertex s w.a w.d w.e &&
  vertex s w.b w.d w.f && vertex s w.c w.e w.f

def balanced (i j k l m : Nat) (w : Weights) : Bool :=
  let a := force w.a 0
  let b := force w.b i
  let c := force w.c j
  let d := force w.d k
  let e := force w.e l
  let f := force w.f m
  dualUnit (add (add a b) c) &&
  dualUnit (sub (add d e) a) &&
  dualUnit (sub f (add b d)) &&
  dualUnit (add (add c e) f) &&  -- negative of the last leaf force
  dualUnit (add (add b c) (add d e))

def test (n : Nat) (w : Weights) : Bool :=
  admissible w && balanced (n/4096%8) (n/512%8) (n/64%8) (n/8%8) (n%8) w
def symbol : Nat → Q
  | 0 => ⟨0,0⟩
  | 1 => ⟨28,-14⟩
  | 2 => ⟨0,14⟩
  | 3 => ⟨14,7⟩
  | 4 => ⟨84,-56⟩
  | 5 => ⟨56,-28⟩
  | 6 => ⟨-56,56⟩
  | 7 => ⟨0,7⟩
  | 8 => ⟨14,0⟩
  | 9 => ⟨42,-14⟩
  | 10 => ⟨-84,63⟩
  | 11 => ⟨84,-49⟩
  | 12 => ⟨8,2⟩
  | 13 => ⟨4,8⟩
  | _ => ⟨20,-2⟩

def recover (z : Nat) : Weights :=
  ⟨symbol (z%16), symbol (z/16%16), symbol (z/256%16),
   symbol (z/4096%16), symbol (z/65536%16), symbol (z/1048576%16)⟩

def verify : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, i, z => test i (recover z) && verify k (i+1) (z/16777216)

def Covered (a b : Nat) : Prop :=
  ∀ n : Nat, a ≤ n → n < b → ∃ w : Weights, test n w = true

theorem cert {k a z : Nat} (h : verify k a z = true) : Covered a (a+k) := by
  induction k generalizing a z with
  | zero => intro n lo hi; omega
  | succ k ih =>
    rw [verify, Bool.and_eq_true] at h
    intro n lo hi
    by_cases hn : n = a
    · exact ⟨recover z, by rw [hn]; exact h.1⟩
    · exact ih h.2 n (by omega) (by omega)

theorem merge {a b c : Nat} (h : Covered a b) (j : Covered b c) :
    Covered a c := by
  intro n l r
  by_cases lt : n < b
  · exact h n l lt
  · exact j n (by omega) r

end Four
