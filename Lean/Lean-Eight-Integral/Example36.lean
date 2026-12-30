import Gap
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


/-- Input multiplied by 28, to avoid division. -/
def v36 : Seven Q := ⟨⟨252,0⟩,⟨504,0⟩,⟨616,0⟩,⟨616,0⟩,⟨700,0⟩,⟨1008,0⟩,⟨1008,0⟩⟩
theorem example36 (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    let x := spell r v36
    InCone x ∧ IsDiskEnvelope r x (2030+1414*r) ∧
      IsPlaneEnvelope r x (2542+1052*r) ∧
      IsRepairEnvelope r x (3248+553*r) ∧
      (2030+1414*r) < (2542+1052*r) ∧ (2542+1052*r) < (3248+553*r) := by
  dsimp only
  have gt := positiveTest_sound r hr hp ⟨706,-499⟩ (by decide +kernel)
  simp only [value] at gt
  have gq := positiveTest_sound r hr hp ⟨512,-362⟩ (by decide +kernel)
  simp only [value] at gq
  have hw := checkW r hr hp v36 40 ⟨3248,553⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show value r ⟨3248,553⟩ = 3248+553*r by simp only [value]; grind] at hw
  have hv := gap_values r (spell r v36) 40 13 (2030+1414*r) (2542+1052*r) (3248+553*r)
    (by decide) (by decide) (by decide) (by grind) (by grind)
    (by simp only [basePrice, face8, base8, spell, scal, value, v36]; grind)
    (by simp only [basePrice, face8, base8, spell, scal, value, v36]; grind) hw
    (by simp only [IsSwitch, addedPrice, face8, extra8, spell, scal, value, v36]; grind)
    (by intro z; simp only [IsSwitch, addedPrice, face8, extra8, spell, scal, value, v36]; grind)
  have hx : InCone (spell r v36) := by simp only [InCone, spell, value, v36]; grind
  exact ⟨hx,hv.1,hv.2.1,hv.2.2,by grind⟩

#print axioms example36

end Four
