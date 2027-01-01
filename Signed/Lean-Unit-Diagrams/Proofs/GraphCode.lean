import Sparse
/- Independent bit test of the presentation of a tree by its two end
   triangles. Computing the equivalence inspects all 512 subsets. -/
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
namespace Disk.Laws
open Lean.Grind.OrderedRing Disk.PressureWitness
attribute [local instance] Semiring.natCast Ring.intCast

def extend (v : Nat) (p : (Nat × Nat) × Bool) : Nat :=
  let mask := (1 <<< p.1.1) ||| (1 <<< p.1.2)
  if p.2 && (v &&& mask != 0) then v ||| mask else v

def sweep (l : List Bool) (v : Nat) := (Mixture.contact.zip l).foldl extend v

/-- Starting from vertex 0, five passes suffice for paths of up to
    five edges. All six vertices are reached if the mask is 63. -/
def spanning (l : List Bool) : Bool :=
  l.length == 9 && l.countP id == 5 &&
    sweep l (sweep l (sweep l (sweep l (sweep l 1)))) == 63

def wing (a b c : Bool) : Wing :=
  if a && b then .both else if c then .linked b else .solo b

def decode : List Bool → Tree
  | [a,b,c,d,e,f,g,h,i] => ⟨wing a b c,d,e,f,wing h i g⟩
  | _ => ⟨.both,false,false,false,.both⟩

def present (l : List Bool) := valid (decode l) && decide (codes (decode l) = l)

theorem roundtrip (t : Tree) : decode (codes t) = t := by
  have one : ∀ u, wing (attach false u) (attach true u) (base u) = u := by
    intro u
    cases u
    · rfl
    · rename_i b; cases b <;> rfl
    · rename_i b; cases b <;> rfl
  simp only [codes,decode,one]

theorem all_masks : ∀ a b c d e f g h i : Bool,
    spanning [a,b,c,d,e,f,g,h,i] = present [a,b,c,d,e,f,g,h,i] := by decide +kernel

theorem graph_agreement (t : Tree) : spanning (codes t) = valid t := by
  unfold codes
  rw [all_masks]
  change present (codes t) = valid t
  simp [present,roundtrip]

theorem fifty_five : allTrees.length=55 := by decide +kernel
#print axioms Disk.Laws.graph_agreement
#print axioms Disk.Laws.all_masks
end Disk.Laws
