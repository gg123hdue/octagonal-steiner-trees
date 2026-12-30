import Scale
import Example9
import Example36
import Example134
open Std Lean.Grind
namespace Four
namespace Lattice
open Lean.Grind.OrderedRing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem attained9 (r b : R) (hr : r*r=2) (hp : 0 ≤ r) (hb : 14*b=1) :
    occurs r ⟨2,3,1,0,1,2,0⟩ false := by
  have ex := example9 r hr hp
  have hx : spell r v9 = expand 14 (prefixes (R:=R) ⟨2,3,1,0,1,2,0⟩) := by
    simp only [spell,v9,value,expand,prefixes,iSeven,Seven.mk.injEq]
    grind
  dsimp only at ex
  rw [hx] at ex
  exact descaled r 14 b (275+179*r) (275+179*r) (350+126*r) _ _ (by grind) hb
    ex.2.1 ex.2.2.1 ex.2.2.2.1 ex.2.2.2.2.1 ex.2.2.2.2.2

theorem minimal9 (r b : R) (hr : r*r=2) (hp : 0 ≤ r) (hb : 14*b=1)
    (z : Vec) (hz : Weak z) (hn : totalZ z ≤ 9) :
    (∃ l q p, IsDiskEnvelope r (prefixes z) l ∧ IsPlaneEnvelope r (prefixes z) q ∧
      IsRepairEnvelope r (prefixes z) p ∧ q<p) ↔
    z = ⟨2,3,1,0,1,2,0⟩ := by
  constructor
  · rintro ⟨l,q,p,_,u,h,k⟩
    exact first9 r hr hp z hz hn p q u h.1 k
  · intro hx
    subst z
    obtain ⟨l,q,p,h1,h2,h3,h4,h5⟩ := attained9 r b hr hp hb
    exact ⟨l,q,p,h1,h2,h3,h5⟩

#print axioms minimal9


theorem attained36 (r b : R) (hr : r*r=2) (hp : 0 ≤ r) (hb : 28*b=1) :
    occurs r ⟨9,9,4,0,3,11,0⟩ true := by
  have ex := example36 r hr hp
  have hx : spell r v36 = expand 28 (prefixes (R:=R) ⟨9,9,4,0,3,11,0⟩) := by
    simp only [spell,v36,value,expand,prefixes,iSeven,Seven.mk.injEq]
    grind
  dsimp only at ex
  rw [hx] at ex
  exact descaled r 28 b (2030+1414*r) (2542+1052*r) (3248+553*r) _ _ (by grind) hb
    ex.2.1 ex.2.2.1 ex.2.2.2.1 ex.2.2.2.2.1 ex.2.2.2.2.2

theorem minimal36 (r b : R) (hr : r*r=2) (hp : 0 ≤ r) (hb : 28*b=1)
    (z : Vec) (hz : Weak z) (hn : totalZ z ≤ 36) :
    (∃ l q p, IsDiskEnvelope r (prefixes z) l ∧ IsPlaneEnvelope r (prefixes z) q ∧
      IsRepairEnvelope r (prefixes z) p ∧ l<q ∧ q<p) ↔
    z = ⟨9,9,4,0,3,11,0⟩ := by
  constructor
  · rintro ⟨l,q,p,h,u,a,g,k⟩
    exact first36 r hr hp z hz hn l p q h.1 g u a.1 k
  · intro hx
    subst z
    obtain ⟨l,q,p,h1,h2,h3,h4,h5⟩ := attained36 r b hr hp hb
    exact ⟨l,q,p,h1,h2,h3,h4,h5⟩

#print axioms minimal36


theorem attained134 (r b : R) (hr : r*r=2) (hp : 0 ≤ r) (hb : 28*b=1) :
    occurs r ⟨35,62,3,1,25,7,1⟩ true := by
  have ex := example134 r hr hp
  have hx : spell r v134 = expand 28 (prefixes (R:=R) ⟨35,62,3,1,25,7,1⟩) := by
    simp only [spell,v134,value,expand,prefixes,iSeven,Seven.mk.injEq]
    grind
  dsimp only at ex
  rw [hx] at ex
  exact descaled r 28 b (8856+6050*r) (8802+6089*r) (13097+3052*r) _ _ (by grind) hb
    ex.2.1 ex.2.2.1 ex.2.2.2.1 ex.2.2.2.2.1 ex.2.2.2.2.2

theorem minimal134 (r b : R) (hr : r*r=2) (hp : 0 ≤ r) (hb : 28*b=1)
    (z : Vec) (hz : Weak z) (hn : totalZ z ≤ 134) (hs : strictZ z) :
    (∃ l q p, IsDiskEnvelope r (prefixes z) l ∧ IsPlaneEnvelope r (prefixes z) q ∧
      IsRepairEnvelope r (prefixes z) p ∧ q<p) ↔
    z = ⟨35,62,3,1,25,7,1⟩ := by
  constructor
  · rintro ⟨l,q,p,_,u,h,k⟩
    exact first134 r hr hp z hz hn hs p q u h.1 k
  · intro hx
    subst z
    obtain ⟨l,q,p,h1,h2,h3,h4,h5⟩ := attained134 r b hr hp hb
    exact ⟨l,q,p,h1,h2,h3,h5⟩

#print axioms minimal134

end Lattice

end Four
