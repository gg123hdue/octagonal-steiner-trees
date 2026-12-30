import Six
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


/-- Binary networks for the six fixed terminals. Any ordering may be used. -/
def Admits₆ (r L : R) : Prop :=
  ∃ (star : Bool) (a b c d e f : Nat) (P S T U : Site R)
    (l m n o p q x y z : R), [a,b,c,d,e,f].Perm labels ∧
    NineArms r star (X₆ r a) (X₆ r b) (X₆ r c) (X₆ r d) (X₆ r e) (X₆ r f)
                     P S T U l m n o p q x y z ∧
    l+m+n+o+p+q+x+y+z ≤ L

theorem six_optimum (r : R) (hr : r*r=2) (hp : 0 < r) :
    Separated r 6 (X₆ r) 4 ∧ UnitPath r 6 (X₆ r) 4 ∧ Admits₆ r (14+2*r) ∧
    ∀ L, Admits₆ r L → 14+2*r ≤ L := by
  obtain ⟨sep,path,hA,hB,hC,hD,hE,hF,hx,hy,hz,_⟩ := example₆_witness r hr hp
  refine ⟨sep,path,?_,?_⟩
  · refine ⟨false,0,1,2,3,4,5,X₆ r 6,X₆ r 7,X₆ r 8,X₆ r 9,
            2,2,1,1,2,2,1+r,1+r,2,List.Perm.refl _,?_,by grind⟩
    have hz' := sound_arm r hr (by grind) (example₆ 9) (example₆ 8) ⟨1,1⟩ (by decide +kernel)
    rw [show value r ⟨1,1⟩ = 1+r by simp only [value]; grind] at hz'
    exact ⟨hA.1,hB.1,hC.1,hD.1,hE.1,hF.1,hx.1,hz',hy.1⟩
  · rintro L ⟨star,a,b,c,d,e,f,P,S,T,U,l,m,n,o,p,q,x,y,z,hp',ha,hl⟩
    have hh := six_site r hr hp star a b c d e f hp' P S T U l m n o p q x y z ha
    have r1 : 1 < r := by
      apply Classical.byContradiction
      intro h
      have u := mul_le_mul_of_nonneg_left (show r ≤ 1 by grind) (show 0 ≤ r by grind)
      grind
    have rn := mul_lt_mul_of_pos_right r1 hp
    split at hh <;> grind

#print axioms six_optimum

end Four
