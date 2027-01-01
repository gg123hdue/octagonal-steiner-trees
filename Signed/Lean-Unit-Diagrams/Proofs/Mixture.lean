import PressureWitness
/- A convex combination for the full pressure solution.
   Start at vertex 1. Each oriented edge attaches one new vertex.
   A tree is used with its orientation forgotten when counting contacts.
   Masses here are multiplied by 80 to avoid all division. -/
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Disk.PressureWitness.Mixture
open Lean.Grind.OrderedRing
abbrev Edge := Nat × Nat
abbrev Tree := List Edge

def grows : List Nat → Tree → Bool
  | seen, [] => seen.length == 6 && [0,1,2,3,4,5].all (seen.contains ·)
  | seen, (a,b)::rest => seen.contains a && !seen.contains b && grows (b::seen) rest

def attaches (core : Tree) : List Tree :=
  [core ++ [(1,0),(3,5)], core ++ [(1,0),(4,5)],
   core ++ [(2,0),(3,5)], core ++ [(2,0),(4,5)]]

def special : List Tree := [[(1,0),(0,2),(2,3),(3,5),(5,4)]]
def groupA : List Tree := attaches [(1,2),(2,3),(3,4)]
def groupB : List Tree := attaches [(1,2),(1,3),(3,4)] ++ attaches [(1,2),(2,4),(4,3)]
def groupC : List Tree := attaches [(1,2),(1,3),(2,4)] ++ attaches [(1,3),(3,4),(4,2)]
def trees : List Tree := special ++ groupA ++ groupB ++ groupC

def has (e : Edge) (t : Tree) : Bool := t.contains e || t.contains e.swap
def contact : List Edge := [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(4,5)]

def code (t : Tree) := contact.map (has · t)

theorem valid :
    (special.length, groupA.length, groupB.length, groupC.length) = (1,4,8,8) ∧
    (trees.map code).Nodup ∧
    trees.all (fun t => grows [1] t && t.all (has · contact)) = true := by
  decide +kernel

abbrev Quad := Nat × Nat × Nat × Nat
def counts (e : Edge) : Quad :=
  (special.countP (has e), groupA.countP (has e),
   groupB.countP (has e), groupC.countP (has e))
def histogram :=
  (counts (0,1), counts (0,2), counts (1,2), counts (1,3), counts (2,3),
   counts (2,4), counts (3,4), counts (3,5), counts (4,5))
theorem frequencies : histogram =
    ((1,2,4,4),(1,2,4,4),(0,4,8,4),(0,0,4,8),(1,4,0,0),
     (0,0,4,8),(0,4,8,4),(1,2,4,4),(1,2,4,4)) := by rfl

attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def mass (r : R) (w : Quad) :=
  (w.1 : R)*(24-8*r) + (w.2.1 : R)*(4+2*r) + (w.2.2.1 : R)*(2*r-1) + (w.2.2.2 : R)*(3-r)

def total (r : R) :=
  mass r (special.length, groupA.length, groupB.length, groupC.length)

def loads (r : R) : Weights R :=
  let (a,b,c,d,e,f,g,h,i) := histogram
  ⟨mass r a, mass r b, mass r c, mass r d, mass r e,
   mass r f, mass r g, mass r h, mass r i⟩

def scale (c : R) (x : Weights R) : Weights R :=
  ⟨c*x.e01,c*x.e02,c*x.e12,c*x.e13,c*x.e23,c*x.e24,c*x.e34,c*x.e35,c*x.e45⟩

variable {r a : R}
theorem positive (hr : r*r=2) (hp : 0≤r) :
    0 < 24-8*r ∧ 0 < 4+2*r ∧ 0 < 2*r-1 ∧ 0 < 3-r := by
  have h : 1<r := by
    apply Classical.byContradiction
    intro hi
    have t := mul_nonneg hp (show 0≤1-r by grind)
    grind
  have h' : r<2 := by
    apply Classical.byContradiction
    intro hi
    have t := mul_nonneg hp (show 0≤r-2 by grind)
    grind
  grind

theorem marginal (r : R) :
    total r = 8*(7+r) ∧ loads r = scale 20 (solution r) := by
  unfold total loads
  rw [valid.1, frequencies]
  simp only [mass, scale, solution, Weights.mk.injEq]
  grind

/-- Every balanced choice of forces has exactly these contact masses,
    scaled by 20 because the balance equations use fourfold weights. -/
theorem balanced_mixture (hr : r*r=2) (hp : 0≤r)
    {x : Weights R} (ok : balanced r a x) :
    a=0 ∧ total r = 8*(7+r) ∧ loads r = scale 20 x := by
  rw [weights_unique hr hp ok]
  exact ⟨unique_force hr hp ok, marginal r⟩

#print axioms Disk.PressureWitness.Mixture.valid
#print axioms Disk.PressureWitness.Mixture.positive
#print axioms Disk.PressureWitness.Mixture.balanced_mixture
end Disk.PressureWitness.Mixture
