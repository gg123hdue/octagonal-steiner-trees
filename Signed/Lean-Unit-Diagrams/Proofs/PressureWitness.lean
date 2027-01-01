import Model

/- Supplement for Lean 4.37.1.  This file checks the recursive tests at
   the parameter singled out by the complete geometric balance equations.
   Their coordinate form and the finite linear system are checked below.
   The link to the geometry is in the accompanying mathematical note.
   We use t+t = 2-r to avoid division in a general ordered ring. -/
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
namespace PressureWitness
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t t₀ : R}
attribute [local instance] Semiring.natCast Ring.intCast

def twiceConst (x : Atom) : Atom := ⟨⟨x.f.a.add x.f.a, x.f.b⟩, x.strict⟩
def check (xs : List Atom) := realizable ⟨2,-1⟩ (xs.map twiceConst)

theorem check_sound (hr : r*r=2) (hp : 0≤r) (ht : t+t=2-r)
    {xs : List Atom} (ok : check xs = true) : Realizes r t xs := by
  intro x hx
  have h := realizable_sound hr hp (u:=⟨2,-1⟩) (rows:=xs.map twiceConst)
    ok (twiceConst x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have e : eval r (value r ⟨2,-1⟩) (twiceConst x).f =
      eval r t x.f + eval r t x.f := by
    simp only [twiceConst, eval, value, Q.add]
    grind
  unfold Atom.holds at h ⊢
  rw [e] at h
  change 0 ≤ eval r t x.f + eval r t x.f ∧
    (x.strict = true → 0 < eval r t x.f + eval r t x.f) at h
  grind

def checkTree (k : Nat) : Spec → Bool
  | .tip i => check (seedCell k i).ft.rows
  | .merge e a b => checkTree k a && checkTree k b &&
      (demandTests k (fork k (a.data k) (b.data k) e).out.rim).any check

theorem retune (hr : r*r=2) (hp : 0≤r) (ht : t+t=2-r)
    {x : Branch} {k : Nat} {u : R} (h : Build r s t₀ k x u)
    (ok : checkTree k x.spec = true) : Build r s t k x u := by
  induction h with
  | leaf i hi f =>
    change check (seedCell _ i).ft.rows = true at ok
    exact .leaf i hi ⟨f.1, span_reads (check_sound hr hp ht ok)⟩
  | @node a b u v e l m orient step costs weights il im =>
    change checkTree k (.merge e a.spec b.spec) = true at ok
    rw [checkTree, data_of_build l, data_of_build m] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨w,h₁,h₂⟩ := List.any_eq_true.mp ok.2
    exact .node e (il ok.1.1) (im ok.1.2) orient step costs
      ⟨w,h₁,check_sound hr hp ht h₂⟩

theorem transfer (hr : r*r=2) (hp : 0≤r) (ht : t+t=2-r)
    {x y : Branch} {k e : Nat} {u v : R}
    (d : Diagram r s t₀ k x y e u v) (p : Pattern k x y e) :
    Diagram r s t k x y e u v := by
  have tests : checkTree k x.spec = true ∧ checkTree k y.spec = true := by
    rcases p.1 with ⟨rfl,_,a,b⟩|⟨rfl,_,a,b⟩ <;> rw [a,b] <;> decide +kernel
  exact ⟨retune hr hp ht d.1 tests.1, retune hr hp ht d.2.1 tests.2, d.2.2⟩

end PressureWitness
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t : R}

/-- Both recursive examples also accept the parameter of the full
    pressure system. No classification tables are imported. -/
theorem both_pressure_examples (hr : r*r=2) (hp : 0≤r) (ht : t+t=2-r) :
    (∃ x y u v, Diagram r 1 t 6 x y 0 u v ∧ Pattern 6 x y 0 ∧
      buildCost r 1 6 x y 0 u v = allowance r x y) ∧
    (∃ x y u v, Diagram r 1 t 7 x y 2 u v ∧ Pattern 7 x y 2 ∧
      buildCost r 1 7 x y 2 u v = allowance r x y) := by
  obtain ⟨⟨x,y,u,v,d,p,c⟩, ⟨a,b,i,j,f,w,g⟩⟩ := both_examples hr hp
  exact ⟨⟨x,y,u,v,PressureWitness.transfer hr hp ht d p,p,c⟩,
         ⟨a,b,i,j,PressureWitness.transfer hr hp ht f w,w,g⟩⟩

#print axioms Disk.both_pressure_examples

namespace PressureWitness
open Lean.Grind.OrderedRing

/-- The nine variables below are four times the unscaled edge pressures.
    They are independent variables, with no assumption of symmetry. -/
structure Weights (R : Type) where
  e01 : R
  e02 : R
  e12 : R
  e13 : R
  e23 : R
  e24 : R
  e34 : R
  e35 : R
  e45 : R

def reverse (x : Weights R) : Weights R :=
  ⟨x.e45,x.e35,x.e34,x.e24,x.e23,x.e13,x.e12,x.e02,x.e01⟩

abbrev Triple (R : Type) := (R × R) × (R × R) × (R × R)

/-- Demands in index order 0,1,2. Those at 5,4,3 are minus the
    same expression on the reversed list of edge pressures. -/
def demands (r : R) (x : Weights R) : Triple R :=
  let q := r-1
  ((q*(x.e01-x.e02), x.e01+x.e02),
   (-q*x.e01-x.e12-q*x.e13, -x.e01-q*x.e12+x.e13),
   (q*x.e02+x.e12+q*x.e23-q*x.e24, -x.e02+q*x.e12+x.e23+x.e24))

def forces (r a : R) : Triple R :=
  ((4*a,4),(2-2*a-4*r,2*a-2),(4*r+2*a-2,2-2*a))

def balanced (r a : R) (x : Weights R) : Prop :=
  demands r x = forces r a ∧ demands r (reverse x) = forces r a

/-- Twice the velocities of the six marks dotted into fourfold forces. -/
def work (r : R) (d e : Triple R) : R :=
  2*d.2.1.1 + (2-2*r)*d.2.1.2 + r*d.2.2.1 + (2-r)*d.2.2.2 -
  ((2+r)*e.2.2.1 + (4-3*r)*e.2.2.2 +
   2*r*e.2.1.1 + (4-2*r)*e.2.1.2 +
   (2+2*r)*e.1.1 + (6-4*r)*e.1.2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem zero_work (hr : r*r=2) (x : Weights R) :
    work r (demands r x) (demands r (reverse x)) = 0 := by
  simp only [work, demands, reverse]
  grind

theorem unique_force (hr : r*r=2) (hp : 0≤r) {x : Weights R} {a : R}
    (ok : balanced r a x) : a = 0 := by
  have h := zero_work hr x
  rw [ok.1,ok.2] at h
  have w : work r (forces r a) (forces r a) = -(8*(2+r))*a := by
    simp only [work, forces]
    grind
  rw [w] at h
  have hpos : 0 < 8*(2+r) := by grind
  by_cases p : 0 < a
  · have m := mul_pos hpos p
    grind
  by_cases n : 0 < -a
  · have m := mul_pos hpos n
    grind
  grind

def solution (r : R) : Weights R := ⟨2,2,1+r,1,2,1,1+r,2,2⟩

theorem actual (hr : r*r=2) : balanced r 0 (solution r) := by
  simp only [balanced,demands,solution,reverse,forces,Prod.mk.injEq]
  grind


theorem left_unique (hr : r*r=2) {x : Weights R}
    (h : demands r x = forces r 0) :
    x.e01=2 ∧ x.e02=2 ∧ x.e12=1+r ∧ x.e13=1 := by
  simp only [demands,forces,Prod.mk.injEq] at h
  obtain ⟨⟨hx,hy⟩,⟨hu,hv⟩,_⟩ := h
  have same : x.e01=x.e02 := by
    have p := congrArg (fun z : R => (1+r)*z) hx
    grind
  have e : x.e01=2 := by grind
  rw [e] at hu hv
  have z : x.e13=(r-1)*x.e12 := by grind
  rw [z] at hu
  have scaled := congrArg (fun s : R => (2+r)*s) hu
  have key : 4*x.e12=4*(1+r) := by grind
  have y : x.e12=1+r := by grind
  rw [y] at z
  grind

theorem weights_unique (hr : r*r=2) (hp : 0≤r)
    {x : Weights R} {a : R} (h : balanced r a x) : x = solution r := by
  have iszero := unique_force hr hp h
  subst a
  have l := left_unique hr h.1
  have m := left_unique hr h.2
  simp only [reverse] at m
  have left := h.1
  simp only [demands,forces,Prod.mk.injEq] at left
  have j := left.2.2.2
  rw [l.2.1,l.2.2.1,m.2.2.2] at j
  have mid : x.e23=2 := by grind
  cases x
  simp only [solution]
  grind

/-- x-coordinate of the inward force at terminal 0 in the model frame.
    Positive sign corresponds to K=6. The negative sign is for K=7. -/
def firstForce (r t : R) (positive : Bool) :=
  if positive then r*(t-1)+1 else -(r*(t-1)+1)

theorem full_compatibility (hr : r*r=2) (hp : 0≤r) (positive : Bool) :
    (∃ x, balanced r (firstForce r t positive) x) ↔ t+t=2-r := by
  constructor
  · rintro ⟨x,hx⟩
    have h := unique_force hr hp hx
    have z : r*(t-1)+1=0 := by unfold firstForce at h; split at h <;> grind
    have w := congrArg (fun s : R => r*s) z
    grind
  · intro ht
    have h : firstForce r t positive = 0 := by
      have z := congrArg (fun s : R => r*s) ht
      unfold firstForce
      split <;> grind
    rw [h]
    exact ⟨solution r,actual hr⟩

theorem old_parameter_fails (hr : r*r=2) (hp : 0≤r) (positive : Bool) :
    ¬ ∃ x, balanced r (firstForce r (3*r-4) positive) x := by
  intro h
  have ht := (full_compatibility hr hp positive).mp h
  have eq : 7*r=10 := by grind
  have w := congrArg (fun s : R => s*s) eq
  grind

#print axioms Disk.PressureWitness.full_compatibility
#print axioms Disk.PressureWitness.old_parameter_fails
#print axioms Disk.PressureWitness.weights_unique
end PressureWitness

end Disk
