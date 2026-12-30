import Failure
import Deriv9
import Deriv36
import Deriv134
open Std Lean.Grind
namespace Four
namespace Lattice
open Lean.Grind.OrderedRing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Uniqueness below and at the claimed threshold. -/
theorem first9 (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (z : Vec) (hz : Weak z) (hn : totalZ z ≤ 9)
    (p q : R) (hu : IsPlaneEnvelope r (prefixes z) q)
    (hf : RepairCap r (prefixes z) p) (lt : q<p) :
    z = ⟨2,3,1,0,1,2,0⟩ := by
  rcases at_defect hf hu lt with h|h|h
  · exact cut_ok r hr hp 9 false ⟨2,3,1,0,1,2,0⟩ 40 0 _ _ valid9_40_0 z hz hn (by simp) (failure_base h)
  · exact cut_ok r hr hp 9 false ⟨2,3,1,0,1,2,0⟩ 41 0 _ _ valid9_41_0 z hz hn (by simp) (failure_base h)
  · exact cut_ok r hr hp 9 false ⟨2,3,1,0,1,2,0⟩ 43 0 _ _ valid9_43_0 z hz hn (by simp) (failure_base h)

#print axioms first9


/-- Uniqueness below and at the claimed threshold. -/
theorem first36 (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (z : Vec) (hz : Weak z) (hn : totalZ z ≤ 36)
    (l p q : R) (hl : DiskBarrier r (prefixes z) l) (g : l<q)
    (hu : IsPlaneEnvelope r (prefixes z) q)
    (hf : RepairCap r (prefixes z) p) (lt : q<p) :
    z = ⟨9,9,4,0,3,11,0⟩ := by
  rcases at_defect hf hu lt with h|h|h
  · rcases failure_pos (by decide) h hl hu.1 g lt with u | ⟨v,w⟩
    · exact cut_ok r hr hp 36 false ⟨9,9,4,0,3,11,0⟩ 40 1 _ _ valid36_40_1 z hz hn (by simp) u
    · exact cut_ok r hr hp 36 false ⟨9,9,4,0,3,11,0⟩ 40 2 _ _ valid36_40_2 z hz hn (by simp) w
  · rcases failure_pos (by decide) h hl hu.1 g lt with u | ⟨v,w⟩
    · exact cut_ok r hr hp 36 false ⟨9,9,4,0,3,11,0⟩ 41 1 _ _ valid36_41_1 z hz hn (by simp) u
    · exact False.elim (v rfl)
  · rcases failure_pos (by decide) h hl hu.1 g lt with u | ⟨v,w⟩
    · exact cut_ok r hr hp 36 false ⟨9,9,4,0,3,11,0⟩ 43 1 _ _ valid36_43_1 z hz hn (by simp) u
    · exact cut_ok r hr hp 36 false ⟨9,9,4,0,3,11,0⟩ 43 2 _ _ valid36_43_2 z hz hn (by simp) w

#print axioms first36


/-- Uniqueness below and at the claimed threshold. -/
theorem first134 (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (z : Vec) (hz : Weak z) (hn : totalZ z ≤ 134) (hs : strictZ z)
    (p q : R) (hu : IsPlaneEnvelope r (prefixes z) q)
    (hf : RepairCap r (prefixes z) p) (lt : q<p) :
    z = ⟨35,62,3,1,25,7,1⟩ := by
  rcases at_defect hf hu lt with h|h|h
  · exact cut_ok r hr hp 134 true ⟨35,62,3,1,25,7,1⟩ 40 0 _ _ valid134_40_0 z hz hn (fun _ => hs) (failure_base h)
  · exact cut_ok r hr hp 134 true ⟨35,62,3,1,25,7,1⟩ 41 0 _ _ valid134_41_0 z hz hn (fun _ => hs) (failure_base h)
  · exact cut_ok r hr hp 134 true ⟨35,62,3,1,25,7,1⟩ 43 0 _ _ valid134_43_0 z hz hn (fun _ => hs) (failure_base h)

#print axioms first134

end Lattice

end Four
