import PeakUpper
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


def mul8 (z t : Q) := Q.mk (z.a*t.a+2*z.b*t.b) (z.a*t.b+z.b*t.a)
def pair8 (g x : Seven Q) :=
  plus (total (mul8 g.a x.a) (mul8 g.b x.b) (mul8 g.c x.c))
       (plus (total (mul8 g.d x.d) (mul8 g.e x.e) (mul8 g.f x.f))
             (mul8 g.g x.g))

theorem mul8_val (r : R) (hr : r*r=2) (z t : Q) :
    value r (mul8 z t) = value r z * value r t := by
  simp only [value, mul8]
  grind

theorem pair8_val (r : R) (hr : r*r=2) (g x : Seven Q) :
    value r (pair8 g x) = face8 r g (spell r x) := by
  simp only [pair8, total, add_value, mul8_val r hr, face8, scal, spell]
  grind

/-- The list 14 Y, so both prices have integral coefficients. -/
def atY : Seven Q := ⟨⟨168,56⟩,⟨420,-14⟩,⟨532,-14⟩,⟨532,-14⟩,⟨532,-14⟩,⟨798,-28⟩,⟨798,-28⟩⟩
def yLow : Q := ⟨1754,995⟩
def yTop : Q := ⟨2142,721⟩

def test_lower8 (x : Seven Q) (s : Q) (g : Seven Q) :=
  nonneg (minus (pair8 g x) (mul8 ⟨328440,0⟩ s))
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem test_lower8_ok (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (x : Seven Q) (s : Q) (g : Seven Q) (h : test_lower8 x s g = true) :
    328440*value r s ≤ face8 r g (spell r x) := by
  have v := sign_correct r hr hp _ h
  rw [sub_value, pair8_val r hr, mul8_val r hr] at v
  have hd : value r ⟨328440,0⟩=328440 := by simp only [value]; grind
  rw [hd] at v
  grind

def peakDiffTest (i : Nat) :=
   test_lower8 atY (if i==40 then yLow else yTop) (base8 i)
theorem price_test_y : (List.range 98).all peakDiffTest = true := by decide +kernel

theorem yRows (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    UnderW r (spell r atY) 40 (value r yTop) := by
  refine ⟨?_,test_lower8_ok r hr hp atY yTop (extra8 40 98) (by decide +kernel),
    test_lower8_ok r hr hp atY yTop (extra8 40 99) (by decide +kernel)⟩
  intro i hi hn
  have c := List.all_eq_true.mp price_test_y i (List.mem_range.mpr hi)
  simp only [peakDiffTest, beq_iff_eq, ite_eq_right hn] at c
  exact test_lower8_ok r hr hp _ _ _ c


def IsDiskEnvelope (r : R) (x : Seven R) (l : R) : Prop :=
  DiskBarrier r x l ∧ ∀ j : Nat, j < 98 → 328440*l ≤ basePrice r x j
def IsPlaneEnvelope (r : R) (x : Seven R) (s : R) : Prop :=
  CorrectionCap r x s ∧ ∀ z, CorrectionCap r x z → z ≤ s

theorem sharp_at_y (r : R) (hr : r*r=2) (hp : 0 ≤ r) :
    InCone (spell r atY) ∧ 0 < (1754+995*r) ∧
    IsDiskEnvelope r (spell r atY) (1754+995*r) ∧
    IsPlaneEnvelope r (spell r atY) (2142+721*r) ∧
    78319*(2142+721*r) = (165877-61904*r)*(1754+995*r) := by
  have small : r < 2 := by
    apply Classical.byContradiction
    intro hn
    have h := mul_le_mul_of_nonneg_right (show 2 ≤ r by grind) hp
    grind
  have hx : InCone (spell r atY) := by
    simp only [InCone, atY, spell, value]
    grind
  have hl : 0 < 1754+995*r := by grind
  have hd : basePrice r (spell r atY) 40 = 328440*(1754+995*r) := by
    simp only [basePrice, face8, base8, spell, atY, scal, value]
    grind
  have hd' : DiskBarrier r (spell r atY) (1754+995*r) :=
    ⟨40, by decide, by grind⟩
  have hw := yRows r hr hp
  have top : value r yTop = 2142+721*r := by simp only [yTop,value]; grind
  have hb := test_lower8_ok r hr hp atY yTop (extra8 40 101) (by decide +kernel)
  rw [top] at hw hb
  have hc : CorrectionCap r (spell r atY) (2142+721*r) :=
    Or.inr (Or.inl ⟨hw,Or.inr hb⟩)
  have eq : 78319*(2142+721*r) = (165877-61904*r)*(1754+995*r) := by grind
  refine ⟨hx,hl,⟨hd',?_⟩,⟨hc,?_⟩,eq⟩
  · intro j hj
    by_cases h : j=40
    · rw [h,hd]
      grind
    · have h' := hw.1 j hj h
      have diff := positiveTest_sound r hr hp ⟨388,-274⟩ (by decide +kernel)
      simp only [value] at diff
      grind
  · intro z hz
    have h' := (peak_upper_corrected r hr hp _ _ _ hx hl hd' hz).1
    grind

#print axioms sharp_at_y

end Four
