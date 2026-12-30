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
def v134 : Seven Q := ⟨⟨980,0⟩,⟨2716,0⟩,⟨2800,0⟩,⟨2828,0⟩,⟨3528,0⟩,⟨3724,0⟩,⟨3752,0⟩⟩
theorem example134 (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    let x := spell r v134
    InCone x ∧ IsDiskEnvelope r x (8856+6050*r) ∧
      IsPlaneEnvelope r x (8802+6089*r) ∧
      IsRepairEnvelope r x (13097+3052*r) ∧
      (8856+6050*r) < (8802+6089*r) ∧ (8802+6089*r) < (13097+3052*r) := by
  dsimp only
  have gt := positiveTest_sound r hr hp ⟨4295,-3037⟩ (by decide +kernel)
  simp only [value] at gt
  have gq := positiveTest_sound r hr hp ⟨-54,39⟩ (by decide +kernel)
  simp only [value] at gq
  have hw := checkW r hr hp v134 41 ⟨13097,3052⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show value r ⟨13097,3052⟩ = 13097+3052*r by simp only [value]; grind] at hw
  have hv := gap_values r (spell r v134) 41 12 (8856+6050*r) (8802+6089*r) (13097+3052*r)
    (by decide) (by decide) (by decide) (by grind) (by grind)
    (by simp only [basePrice, face8, base8, spell, scal, value, v134]; grind)
    (by simp only [basePrice, face8, base8, spell, scal, value, v134]; grind) hw
    (by simp only [IsSwitch, addedPrice, face8, extra8, spell, scal, value, v134]; grind)
    (by intro z; simp only [IsSwitch, addedPrice, face8, extra8, spell, scal, value, v134]; grind)
  have hx : InCone (spell r v134) := by simp only [InCone, spell, value, v134]; grind
  exact ⟨hx,hv.1,hv.2.1,hv.2.2,by grind⟩

#print axioms example134

end Four
