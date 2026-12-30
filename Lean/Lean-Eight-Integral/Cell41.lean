import Rows8
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/-- Deficits of the binding rows and of the requisite order gaps. -/
def slack41 (r : R) (x : Seven R) (s : R) : Seven R :=
  ⟨basePrice r x 12 - 328440*s,
   basePrice r x 31 - 328440*s,
   basePrice r x 37 - 328440*s,
   basePrice r x 47 - 328440*s,
   addedPrice r x 41 99 - 328440*s,
   328440*(x.d-x.c),
   328440*(x.g-x.f)⟩
def coeff41 : Seven Q :=
  ⟨⟨6286954272,-4407281732⟩,⟨419872056,-281631396⟩,⟨-4456040292,3161160566⟩,⟨-590936468,695804936⟩,⟨-3556172518,2515008222⟩,⟨30288603364,-21412318813⟩,⟨2921111056,-2065503508⟩⟩
def tail41 : Q := ⟨-2380177732,1683060596⟩

theorem identity41 (r : R) (hr : r*r=2) (x : Seven R) (l s : R) :
    6178 * 328440 * residual8 r l s =
    6178 * rate8 r * (328440*l-basePrice r x 41) +
    scal (spell r coeff41) (slack41 r x s) + value r tail41 * (328440*s) := by
  simp only [residual8, rate8, slack41, coeff41, tail41, basePrice, addedPrice,
     face8, scal, spell, base8, extra8, value]
  grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem weights41 (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    Strong (spell r coeff41) := by
  exact ⟨positiveTest_sound r hr hp ⟨6286954272,-4407281732⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨419872056,-281631396⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨-4456040292,3161160566⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨-590936468,695804936⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨-3556172518,2515008222⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨30288603364,-21412318813⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨2921111056,-2065503508⟩ (by decide +kernel)⟩

theorem signs41 {r s : R} {x : Seven R} (hx : InCone x) (h : UnderW r x 41 s) :
    Weak (slack41 r x s) := by
  obtain ⟨_,b,c,d,e,f,g⟩ := hx
  have h12 := h.1 12 (by decide) (by decide)
  have h31 := h.1 31 (by decide) (by decide)
  have h37 := h.1 37 (by decide) (by decide)
  have h47 := h.1 47 (by decide) (by decide)
  have h99 := h.2.2
  simp only [Weak, slack41]
  grind

end Four
