import Gap
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


/-- Input multiplied by 14, to avoid division. -/
def v9 : Seven Q := ⟨⟨28,0⟩,⟨70,0⟩,⟨84,0⟩,⟨84,0⟩,⟨98,0⟩,⟨126,0⟩,⟨126,0⟩⟩
theorem example9 (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    let x := spell r v9
    InCone x ∧ IsDiskEnvelope r x (275+179*r) ∧
      IsPlaneEnvelope r x (275+179*r) ∧
      IsRepairEnvelope r x (350+126*r) ∧
      (275+179*r) = (275+179*r) ∧ (275+179*r) < (350+126*r) := by
  dsimp only
  have gt := positiveTest_sound r hr hp ⟨75,-53⟩ (by decide +kernel)
  simp only [value] at gt
  have gz := positiveTest_sound r hr hp ⟨-54,39⟩ (by decide +kernel)
  simp only [value] at gz
  have hw := checkW r hr hp v9 40 ⟨350,126⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show value r ⟨350,126⟩ = 350+126*r by simp only [value]; grind] at hw
  have hv := gap_values r (spell r v9) 40 48 (275+179*r) (275+179*r) (350+126*r)
    (by decide) (by decide) (by decide) (by grind) (by grind)
    (by simp only [basePrice, face8, base8, spell, scal, value, v9]; grind)
    (by simp only [basePrice, face8, base8, spell, scal, value, v9]; grind) hw
    (by simp only [IsSwitch, addedPrice, face8, extra8, spell, scal, value, v9]; grind)
    (by intro z; simp only [IsSwitch, addedPrice, face8, extra8, spell, scal, value, v9]; grind)
  have hx : InCone (spell r v9) := by simp only [InCone, spell, value, v9]; grind
  exact ⟨hx,hv.1,hv.2.1,hv.2.2,by grind⟩

#print axioms example9

end Four
