import Combine
open Std Lean.Grind
namespace Four
namespace Lattice
open Lean.Grind.OrderedRing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/-- Base indices 0,...,97, direct prices 98 and 99, switches 100 and 101. -/
def price (i j : Nat) := if j<98 then base8 j else extra8 i j

def permitted (i v j k : Nat) : Bool :=
  decide ((j < 100 ∧ j ≠ i ∧ (k=100 ∨ (k=101 ∧ i ≠ 41))) ∨
          (v ≠ 0 ∧ j=99+v ∧ k=i))

def failures (r : R) (x : Seven R) (i v : Nat) [LT R] : Prop :=
  ∀ j k, permitted i v j k = true →
    face8 r (price i k) x < face8 r (price i j) x

structure Evidence where
  j : Nat
  k : Nat
  m : Int
  a : Vec

def Evidence.test (i v : Nat) (e : Evidence) : Bool :=
  permitted i v e.j e.k && decide (0 < e.m) &&
  approxTest e.m e.a (tailSums (price i e.j)) (tailSums (price i e.k))

def Evidence.lin (e : Evidence) : Lin := ⟨e.a,-1⟩

def totalZ (z : Vec) := z.a+z.b+z.c+z.d+z.e+z.f+z.g
def strictZ (z : Vec) := 1≤z.b ∧ 1≤z.c ∧ 1≤z.d ∧ 1≤z.e ∧ 1≤z.f ∧ 1≤z.g

def base (n : Int) (s : Bool) (E : List Evidence) : List Lin :=
  let d := if s then (1:Int) else 0
  ⟨⟨-1,-1,-1,-1,-1,-1,-1⟩,n⟩ :: lower 0 0 :: lower 1 d :: lower 2 d ::
    lower 3 d :: lower 4 d :: lower 5 d :: lower 6 d :: E.map Evidence.lin

def inspect (n : Int) (s : Bool) (p : Vec) (i v : Nat)
    (E : List Evidence) (b : Deriv) : Bool :=
  E.all (Evidence.test i v) && confirms p (base n s E) b

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem cut_ok (r : R) (hr : r*r=2) (hp : 0 ≤ r) (n : Int) (s : Bool)
    (p : Vec) (i v : Nat) (E : List Evidence) (b : Deriv)
    (ok : inspect n s p i v E b = true)
    (z : Vec) (hz : Weak z) (hn : totalZ z ≤ n) (hs : s=true → strictZ z)
    (h : failures r (prefixes z) i v) : z=p := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at ok
  apply confirms_ok z p hz (base n s E) _ b ok.2
  have H : holds z (E.map Evidence.lin) := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    have hh := ok.1 e he
    simp only [Evidence.test,Bool.and_eq_true,decide_eq_true_eq] at hh
    have hh' := approx_sound r hr hp e.m e.a z _ _ hh.1.2 hz (h e.j e.k hh.1.1) hh.2
    simp only [calcL,Evidence.lin]
    omega
  cases s <;> simp only [base,holds_cons,lower,restrict,H,calcL,scal,ite_true,
    Bool.false_eq_true,ite_false] <;> simp [strictZ,totalZ,Weak] at hz hn hs ⊢ <;> omega

end Lattice

end Four
