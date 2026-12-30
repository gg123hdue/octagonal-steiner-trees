import AtPeak
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


def entriesPositive (v : Seven Q) := positiveTest v.a && positiveTest v.b &&
    positiveTest v.c && positiveTest v.d && positiveTest v.e &&
    positiveTest v.f && positiveTest v.g

theorem coefficients_positive :
    (List.range 98).all (fun j => entriesPositive (base8 j)) = true := by
  decide +kernel

theorem scale_positive (r : R) (hr : r*r=2) (hp : 0 ≤ r) (j : Nat)
    (hj : j<98) : Strong (spell r (base8 j)) := by
  have h := List.all_eq_true.mp coefficients_positive j (List.mem_range.mpr hj)
  simp only [entriesPositive, Bool.and_eq_true, and_assoc] at h
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  exact ⟨positiveTest_sound r hr hp _ a,positiveTest_sound r hr hp _ b,
         positiveTest_sound r hr hp _ c,positiveTest_sound r hr hp _ d,
         positiveTest_sound r hr hp _ e,positiveTest_sound r hr hp _ f,
         positiveTest_sound r hr hp _ g⟩

theorem disk_positive (r : R) (hr : r*r=2) (hp : 0 ≤ r) (x : Seven R)
    (hx : InCone x) (hn : 0 < x.g) (l : R) (hd : DiskBarrier r x l) :
    0 < l := by
  have hx' : Weak x := by unfold InCone at hx; unfold Weak; grind
  obtain ⟨j,hj,b⟩ := hd
  have v := weighted_slack (scale_positive r hr hp j hj) hx'
  have nv : ¬ Vanish x := by unfold Vanish; grind
  unfold basePrice face8 at b
  grind

/-- Algebraic maximum, given only the two indicated one-sided comparisons.
    This is independent of how the costs are obtained. -/
theorem sharp_estimate (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (x : Seven R) (l s : R) (hx : InCone x) (hn : 0 < x.g)
    (hd : DiskBarrier r x l) (hw : RepairCap r x s) :
    0 < l ∧ 78319*(s-l) ≤ (87558-61904*r)*l ∧
    (78319*(s-l) = (87558-61904*r)*l → PeakLine r x s ∧ 0 < s) := by
  have hl := disk_positive r hr hp x hx hn l hd
  have p := peak_upper r hr hp x l s hx hl hd hw
  have g := mul_lt_mul_of_pos_right (rate_gap r hr hp) hl
  unfold rate8 at g
  grind

#print axioms sharp_estimate

end Four
