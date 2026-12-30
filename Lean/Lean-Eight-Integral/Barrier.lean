import Cell40
import Cell41
import Cell43
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


theorem bind40 {r l s : R} {x : Seven R} (hr : r*r=2) (hp : 0 ≤ r)
    (hx : InCone x) (hw : UnderW r x 40 s) (hf : basePrice r x 40 ≤ 328440*l) :
    0 ≤ residual8 r l s ∧ (residual8 r l s = 0 → Vanish (slack40 r x s)) := by
  have hid := identity40 r hr x l s
  have h0 := rate_gap r hr hp
  have hb := mul_nonneg (show 0 ≤ rate8 r by grind)
    (show 0 ≤ 328440*l-basePrice r x 40 by grind)
  have wn := weighted_slack (weights40 r hr hp) (signs40 hx hw)
  have htail : value r tail40 = 0 := by simp only [tail40,value]; grind
  rw [htail] at hid
  grind

theorem strict41 {r l s : R} {x : Seven R} (hr : r*r=2) (hp : 0 ≤ r) (hs : 0 < s)
    (hx : InCone x) (hw : UnderW r x 41 s) (hf : basePrice r x 41 ≤ 328440*l) :
    0 < residual8 r l s := by
  have hid := identity41 r hr x l s
  have h0 := rate_gap r hr hp
  have hb := mul_nonneg (show 0 ≤ rate8 r by grind)
    (show 0 ≤ 328440*l-basePrice r x 41 by grind)
  have wn := (weighted_slack (weights41 r hr hp) (signs41 hx hw)).1
  have pt := positiveTest_sound r hr hp tail41 (by decide +kernel)
  have ht := mul_lt_mul_of_pos_left hs pt
  grind

theorem strict43 {r l s : R} {x : Seven R} (hr : r*r=2) (hp : 0 ≤ r) (hs : 0 < s)
    (hx : InCone x) (hw : UnderW r x 43 s) (hf : basePrice r x 43 ≤ 328440*l) :
    0 < residual8 r l s := by
  have hid := identity43 r hr x l s
  have h0 := rate_gap r hr hp
  have hb := mul_nonneg (show 0 ≤ rate8 r by grind)
    (show 0 ≤ 328440*l-basePrice r x 43 by grind)
  have wn := (weighted_slack (weights43 r hr hp) (signs43 hx hw)).1
  have pt := positiveTest_sound r hr hp tail43 (by decide +kernel)
  have ht := mul_lt_mul_of_pos_left hs pt
  grind

theorem profile_control {r l s : R} {x : Seven R} (hr : r*r=2) (hp : 0 ≤ r)
    (hx : InCone x) (hl : 0 < l) (hd : DiskBarrier r x l) (hw : RepairCap r x s) :
    0 ≤ residual8 r l s ∧ (residual8 r l s = 0 → Vanish (slack40 r x s)) := by
  by_cases hs : l < s
  · rcases hw with h|h|h|h
    · obtain ⟨j,hj,he⟩ := hd
      have c := h j hj
      grind
    · exact bind40 hr hp hx h (force_base hd h hs)
    · have hi := strict41 hr hp (by grind) hx h (force_base hd h hs)
      grind
    · have hi := strict43 hr hp (by grind) hx h (force_base hd h hs)
      grind
  · have h := mul_lt_mul_of_pos_right (rate_gap r hr hp) hl
    unfold residual8
    grind

end Four
