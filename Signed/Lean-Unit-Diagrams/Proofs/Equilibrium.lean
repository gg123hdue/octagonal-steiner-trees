import Diagram
import GraphCode
/- Read this after Diagram. The new statements concern the complete
   pressure equations at recursive equality, using the six normalized
   marks. No hypothesis of complete equilibrium has been added to Build. -/
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Disk
open Lean.Grind.OrderedRing PressureWitness ContactEdges Laws
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t u v : R} {k e : Nat} {x y : Branch}

theorem complete_pressure (hr : r*r=2) (hp : 0≤r) (mode : k<8)
    (d : Diagram r s t k x y e u v)
    (eq : buildCost r s k x y e u v = allowance r x y) :
    s=1 ∧ Pattern k x y e ∧
    (∀ z, Diagram r s z k x y e u v ↔ Band.interval r z k) ∧
    (∀ z w, Diagram r s z k x y e u v ∧ fullSystem r z k x y e w ↔
            z+z=2-r ∧ w=solution r) := by
  obtain ⟨hs,p,_⟩ := (unit_bound hr hp mode d).2 eq
  refine ⟨hs,p,fun _ => Band.exact_range hr hp d p,?_⟩
  intro z w
  constructor
  · rintro ⟨h,b⟩
    exact (force_law hr hp h p w).mp b
  · intro a
    have range := Laws.range_r hr hp
    have zmem : Band.interval r z k := by unfold Band.interval; grind
    have g := (Band.exact_range hr hp d p).mpr zmem
    exact ⟨g,(force_law hr hp g p w).mpr a⟩

/-- Measures are scaled by 20, pressure variables by 4. -/
def marginals (l : Law R) : Weights R :=
  ⟨weight l (fun t => attach false t.l), weight l (fun t => attach true t.l),
   weight l (fun t => Laws.base t.l), weight l Tree.a, weight l Tree.b, weight l Tree.c,
   weight l (fun t => Laws.base t.r), weight l (fun t => attach false t.r),
   weight l (fun t => attach true t.r)⟩
def treeLaw (r : R) (w : Weights R) (l : Law R) :=
  Laws.supported l ∧ weight l (fun _ => true) = 14+2*r ∧
  marginals l = Mixture.scale 5 w

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem law_iff {l : Law R} :
    treeLaw r (solution r) l ↔ Laws.OK r l := by
  simp only [treeLaw,marginals,Mixture.scale,solution,Weights.mk.injEq]
  constructor
  · rintro ⟨h,k,b⟩
    refine ⟨h,k,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i; cases i <;> grind
    · intro i; cases i <;> grind
    all_goals grind
  · intro h
    refine ⟨h.trees,h.total,?_⟩
    have a := h.left false
    have b := h.left true
    have c := h.right false
    have d := h.right true
    have e := h.e12
    have f := h.e13
    have g := h.e23
    have i := h.e24
    have j := h.e34
    grind

theorem sparse_pressure (hr : r*r=2) (hp : 0≤r) (mode : k<8)
    (d : Diagram r s t k x y e u v)
    (eq : buildCost r s k x y e u v = allowance r x y)
    (z : R) (l : Law R) :
    (Diagram r s z k x y e u v ∧ l.length≤5 ∧
      ∃ w, fullSystem r z k x y e w ∧ treeLaw r w l) ↔
    z+z=2-r ∧ ∃ i j, l.Perm (canonicalLaw r i j) := by
  have f := (complete_pressure hr hp mode d eq).2.2.2 z
  constructor
  · rintro ⟨diagram,n,w,b,h⟩
    obtain ⟨hz,rfl⟩ := (f w).mp ⟨diagram,b⟩
    exact ⟨hz,Laws.classify hr hp (law_iff.mp h) n⟩
  · rintro ⟨hz,tables⟩
    obtain ⟨ok,n⟩ := (Laws.iff_minimal hr hp).mpr tables
    obtain ⟨dia,b⟩ := (f _).mpr ⟨hz,rfl⟩
    exact ⟨dia,by omega,solution r,b,law_iff.mpr ok⟩

#print axioms Disk.complete_pressure
#print axioms Disk.sparse_pressure
end Disk
