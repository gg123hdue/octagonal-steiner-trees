import AtPeak
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


def IsRepairEnvelope (r : R) (x : Seven R) (p : R) : Prop :=
  RepairCap r x p ∧ ∀ z, RepairCap r x z → z ≤ p

def IsSwitch (r : R) (x : Seven R) (i : Nat) (z : R) : Prop :=
  328440*z ≤ addedPrice r x i 100 ∨ (i ≠ 41 ∧ 328440*z ≤ addedPrice r x i 101)

theorem gap_values (r : R) (x : Seven R) (i j : Nat) (l q p : R)
    (hi : i=40 ∨ i=41 ∨ i=43) (hj : j<98) (hn : j≠i)
    (hl : l ≤ q) (hp : q < p)
    (h1 : basePrice r x i = 328440*l)
    (h2 : basePrice r x j = 328440*p)
    (hw : UnderW r x i p)
    (hs : IsSwitch r x i q) (hu : ∀ z, IsSwitch r x i z → z ≤ q) :
    IsDiskEnvelope r x l ∧ IsPlaneEnvelope r x q ∧ IsRepairEnvelope r x p := by
  have hi' : i < 98 := by omega
  have co : ∀ k, k ≠ i → ∀ t, UnderW r x k t → t ≤ l := by
    intro k hk t ht
    have he := ht.1 i hi' (Ne.symm hk)
    grind
  have up : ∀ t, UnderW r x i t → t ≤ p := by
    intro t ht
    have he := ht.1 j hj hn
    grind
  have wo : UnderW r x i q := by
    refine ⟨?_, ?_, ?_⟩
    · intro n hh ne
      have g := hw.1 n hh ne
      grind
    · have g := hw.2.1
      grind
    · have g := hw.2.2
      grind
  have uq : ∀ k t, UnderW r x k t → IsSwitch r x k t → t ≤ q := by
    intro k t h s
    by_cases eq : k=i
    · subst k
      exact hu t s
    · have h' := co k eq t h
      grind
  constructor
  · refine ⟨⟨i, hi', by grind⟩,?_⟩
    intro k hk
    by_cases eq : k=i
    · grind
    · have h := hw.1 k hk eq
      grind
  constructor
  · constructor
    · unfold CorrectionCap
      unfold IsSwitch at hs
      rcases hi with h|h|h <;> subst i <;> grind
    · intro z hz
      rcases hz with b|⟨h,a⟩|⟨h,a⟩|⟨h,a⟩
      · have h := b i hi'
        grind
      · apply uq 40 z h
        unfold IsSwitch
        grind
      · exact uq 41 z h (Or.inl a)
      · apply uq 43 z h
        unfold IsSwitch
        grind
  · constructor
    · unfold RepairCap
      rcases hi with h|h|h <;> subst i <;> grind
    · intro z hz
      have all : ∀ k, UnderW r x k z → z ≤ p := by
        intro k ht
        by_cases eq : k=i
        · subst k
          exact up z ht
        · have h' := co k eq z ht
          grind
      rcases hz with b|h|h|h
      · have h := b i hi'
        grind
      · exact all 40 h
      · exact all 41 h
      · exact all 43 h

theorem checkW (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (x : Seven Q) (i : Nat) (p : Q)
    (h0 : (List.range 98).all (fun j => (j==i) || test_lower8 x p (base8 j)) = true)
    (h1 : test_lower8 x p (extra8 i 98) = true)
    (h2 : test_lower8 x p (extra8 i 99) = true) :
    UnderW r (spell r x) i (value r p) := by
  refine ⟨?_,test_lower8_ok r hr hp x p (extra8 i 98) h1,
    test_lower8_ok r hr hp x p (extra8 i 99) h2⟩
  intro j hj hn
  have c := List.all_eq_true.mp h0 j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, beq_iff_eq] at c
  exact test_lower8_ok r hr hp _ _ _ (c.resolve_left hn)

end Four
