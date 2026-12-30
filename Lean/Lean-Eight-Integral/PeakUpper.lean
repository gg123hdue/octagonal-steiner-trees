import Recover8
import Barrier
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


/-- A condition for t to be at most Q(x) as defined in the paper. -/
def CorrectionCap (r : R) (x : Seven R) (t : R) : Prop :=
  (∀ j : Nat, j < 98 → 328440*t ≤ basePrice r x j) ∨
  (UnderW r x 40 t ∧ (328440*t ≤ addedPrice r x 40 100 ∨
                     328440*t ≤ addedPrice r x 40 101)) ∨
  (UnderW r x 41 t ∧ 328440*t ≤ addedPrice r x 41 100) ∨
  (UnderW r x 43 t ∧ (328440*t ≤ addedPrice r x 43 100 ∨
                     328440*t ≤ addedPrice r x 43 101))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cap_mono {r t : R} {x : Seven R} (h : CorrectionCap r x t) :
    RepairCap r x t := by
  unfold CorrectionCap at h
  unfold RepairCap
  grind

/-- l is at least the lower envelope, and s is at most the repair
    envelope. No optimization or geometry assumptions enter this implication. -/
theorem peak_upper (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (x : Seven R) (l s : R) (hx : InCone x) (hl : 0 < l)
    (hd : DiskBarrier r x l) (hw : RepairCap r x s) :
    78319*s ≤ (165877-61904*r)*l ∧
    (78319*s = (165877-61904*r)*l → PeakLine r x s) := by
  have h := profile_control hr hp hx hl hd hw
  constructor
  · have hb := h.1
    unfold residual8 rate8 at hb
    grind
  · intro he
    apply slack_kernel r hr x s
    exact h.2 (by unfold residual8 rate8; grind)

theorem peak_upper_corrected (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (x : Seven R) (l s : R) (hx : InCone x) (hl : 0 < l)
    (hd : DiskBarrier r x l) (hw : CorrectionCap r x s) :
    78319*s ≤ (165877-61904*r)*l ∧
    (78319*s = (165877-61904*r)*l → PeakLine r x s) :=
  peak_upper r hr hp x l s hx hl hd (cap_mono hw)

#print axioms peak_upper
#print axioms peak_upper_corrected

end Four
