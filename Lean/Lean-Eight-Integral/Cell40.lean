import Rows8
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/-- Deficits of the binding rows and of the requisite order gaps. -/
def slack40 (r : R) (x : Seven R) (s : R) : Seven R :=
  ⟨basePrice r x 10 - 328440*s,
   basePrice r x 13 - 328440*s,
   basePrice r x 48 - 328440*s,
   addedPrice r x 40 99 - 328440*s,
   328440*(x.d-x.c),
   328440*(x.e-x.d),
   328440*(x.g-x.f)⟩
def coeff40 : Seven Q :=
  ⟨⟨58560,-40989⟩,⟨-38528,33644⟩,⟨46296,15710⟩,⟨11991,-8365⟩,⟨-261279,184876⟩,⟨87558,-61904⟩,⟨87558,-61904⟩⟩
def tail40 : Q := ⟨0,0⟩

theorem identity40 (r : R) (hr : r*r=2) (x : Seven R) (l s : R) :
    1 * 328440 * residual8 r l s =
    1 * rate8 r * (328440*l-basePrice r x 40) +
    scal (spell r coeff40) (slack40 r x s) + value r tail40 * (328440*s) := by
  simp only [residual8, rate8, slack40, coeff40, tail40, basePrice, addedPrice,
     face8, scal, spell, base8, extra8, value]
  grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem weights40 (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    Strong (spell r coeff40) := by
  exact ⟨positiveTest_sound r hr hp ⟨58560,-40989⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨-38528,33644⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨46296,15710⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨11991,-8365⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨-261279,184876⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨87558,-61904⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨87558,-61904⟩ (by decide +kernel)⟩

theorem signs40 {r s : R} {x : Seven R} (hx : InCone x) (h : UnderW r x 40 s) :
    Weak (slack40 r x s) := by
  obtain ⟨_,b,c,d,e,f,g⟩ := hx
  have h10 := h.1 10 (by decide) (by decide)
  have h13 := h.1 13 (by decide) (by decide)
  have h48 := h.1 48 (by decide) (by decide)
  have h99 := h.2.2
  simp only [Weak, slack40]
  grind

end Four
