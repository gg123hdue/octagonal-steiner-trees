import Rows8
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/-- Deficits of the binding rows and of the requisite order gaps. -/
def slack43 (r : R) (x : Seven R) (s : R) : Seven R :=
  ⟨basePrice r x 14 - 328440*s,
   basePrice r x 31 - 328440*s,
   basePrice r x 49 - 328440*s,
   addedPrice r x 43 98 - 328440*s,
   addedPrice r x 43 99 - 328440*s,
   328440*(x.c-x.b),
   328440*(x.g-x.f)⟩
def coeff43 : Seven Q :=
  ⟨⟨-17650914716,39517588048⟩,⟨-16711836246,12447267448⟩,⟨143490514716,133430389954⟩,⟨690526892356,-486308795280⟩,⟨-35157332336,25310554654⟩,⟨99929548588,-70547524841⟩,⟨29164073752,-20585235576⟩⟩
def tail43 : Q := ⟨389769260252,-275602995176⟩

theorem identity43 (r : R) (hr : r*r=2) (x : Seven R) (l s : R) :
    4784638 * 328440 * residual8 r l s =
    4784638 * rate8 r * (328440*l-basePrice r x 43) +
    scal (spell r coeff43) (slack43 r x s) + value r tail43 * (328440*s) := by
  simp only [residual8, rate8, slack43, coeff43, tail43, basePrice, addedPrice,
     face8, scal, spell, base8, extra8, value]
  grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem weights43 (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    Strong (spell r coeff43) := by
  exact ⟨positiveTest_sound r hr hp ⟨-17650914716,39517588048⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨-16711836246,12447267448⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨143490514716,133430389954⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨690526892356,-486308795280⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨-35157332336,25310554654⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨99929548588,-70547524841⟩ (by decide +kernel),
         positiveTest_sound r hr hp ⟨29164073752,-20585235576⟩ (by decide +kernel)⟩

theorem signs43 {r s : R} {x : Seven R} (hx : InCone x) (h : UnderW r x 43 s) :
    Weak (slack43 r x s) := by
  obtain ⟨_,b,c,d,e,f,g⟩ := hx
  have h14 := h.1 14 (by decide) (by decide)
  have h31 := h.1 31 (by decide) (by decide)
  have h49 := h.1 49 (by decide) (by decide)
  have h98 := h.2.1
  have h99 := h.2.2
  simp only [Weak, slack43]
  grind

end Four
