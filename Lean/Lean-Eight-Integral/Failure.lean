import Inequality
open Std Lean.Grind
namespace Four
namespace Lattice
open Lean.Grind.OrderedRing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def defect (r : R) (x : Seven R) (p : R) (i : Nat) :=
  UnderW r x i p ∧ ¬ IsSwitch r x i p

theorem at_defect {r p q : R} {x : Seven R}
    (h : RepairCap r x p) (u : IsPlaneEnvelope r x q) (lt : q < p) :
    defect r x p 40 ∨ defect r x p 41 ∨ defect r x p 43 := by
  have bad : ¬ CorrectionCap r x p := by
    intro a
    have g := u.2 _ a
    grind
  unfold RepairCap at h
  unfold CorrectionCap at bad
  unfold defect IsSwitch
  grind

theorem over_all {r p : R} {x : Seven R} {i : Nat} (h : defect r x p i)
    (j k : Nat) (hj : j<100) (ne : j≠i) (hk : k=100 ∨ k=101 ∧ i≠41) :
    face8 r (price i k) x < face8 r (price i j) x := by
  obtain ⟨⟨w,a,b⟩,u⟩ := h
  have h₁ : 328440*p ≤ face8 r (price i j) x := by
    unfold price
    by_cases hj' : j<98
    · simp only [ite_eq_left hj']
      exact w j hj' ne
    · simp only [ite_eq_right hj']
      rcases (show j=98 ∨ j=99 by omega) with h|h
      · subst j
        exact a
      · subst j
        exact b
  have h₂ : face8 r (price i k) x < 328440*p := by
    unfold IsSwitch addedPrice at u
    rcases hk with h|⟨h,g⟩ <;> subst k <;> simp [price] <;> grind
  grind

theorem failure_base {r p : R} {x : Seven R} {i : Nat} (h : defect r x p i) :
    failures r x i 0 := by
  intro j k hj
  simp only [permitted,decide_eq_true_eq] at hj
  exact over_all h j k (by omega) (by omega) (by omega)

theorem failure_pos {r l p q : R} {x : Seven R} {i : Nat} (hi : i<98)
    (h : defect r x p i) (hl : DiskBarrier r x l)
    (hu : CorrectionCap r x q) (g : l<q) (k : q<p) :
    failures r x i 1 ∨ (i ≠ 41 ∧ failures r x i 2) := by
  have hi' := force_base hl h.1 (show l<p by grind)
  have other : ∀ j, UnderW r x j q → j=i := by
    intro j w
    by_cases e : i=j
    · exact e.symm
    · have h' := w.1 i hi e
      grind
  have sw : IsSwitch r x i q := by
    rcases hu with b|⟨u,a⟩|⟨u,a⟩|⟨u,a⟩
    · have r' := b i hi
      grind
    · have e := other 40 u
      subst i
      unfold IsSwitch
      grind
    · have e := other 41 u
      subst i
      exact Or.inl a
    · have e := other 43 u
      subst i
      unfold IsSwitch
      grind
  have got : ∀ v, 328440*q ≤ addedPrice r x i (99+v) → failures r x i v := by
    intro v hv j r' h'
    simp only [permitted,decide_eq_true_eq] at h'
    rcases h' with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact over_all h j r' a b c
    · subst j r'
      unfold basePrice at hi'
      unfold addedPrice at hv
      unfold price
      rw [ite_eq_left hi,ite_eq_right (by omega : ¬99+v<98)]
      grind
  rcases sw with a|⟨a,b⟩
  · exact Or.inl (got 1 a)
  · exact Or.inr ⟨a,got 2 b⟩

end Lattice

end Four
