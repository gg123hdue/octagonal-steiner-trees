import MotionLevels

/-! Inserting a point in a cyclic numbering and choosing a new first
point. The closing side is treated by the same operation at slot n. -/

set_option autoImplicit false
namespace Oct.Motion.Number

def Near (n i j : ℕ) : Prop :=
  i+1 = j ∨ j+1 = i ∨ i = 0 ∧ j+1 = n ∨ j = 0 ∧ i+1 = n

def shift (k i : ℕ) := if i < k then i else i+1

theorem shift_inj (k : ℕ) : Function.Injective (shift k) := by
  intro i j h
  unfold shift at h
  split_ifs at h <;> omega

theorem shift_ne (k i : ℕ) : shift k i ≠ k := by unfold shift; split <;> omega

theorem shift_bound {n i : ℕ} (k : ℕ) (h : i < n) : shift k i < n+1 := by
  unfold shift
  split <;> omega

theorem shift_lt {k i j : ℕ} (h : shift k i < shift k j) : i < j := by
  unfold shift at h
  split_ifs at h <;> omega

theorem near_sym {n i j : ℕ} : Near n i j ↔ Near n j i := by unfold Near; omega

theorem never_near {n i j k l : ℕ} (a : i < j) (b : j < k) (c : k < l) (d : l < n) :
    ¬Near n i k ∧ ¬Near n j l := by unfold Near; omega

def Slot (n a b k : ℕ) : Prop :=
  k ≤ n ∧ (∀ i < n, Near (n+1) k (shift k i) ↔ i=a ∨ i=b) ∧
    ∀ i < n, ∀ j < n, Near (n+1) (shift k i) (shift k j) ↔
      Near n i j ∧ ¬Pair a b i j

theorem choose_slot {n a b : ℕ} (hn : 3 ≤ n) (ha : a < n) (hb : b < n)
    (h : Near n a b) : ∃ k, Slot n a b k := by
  rcases h with h|h|h|h
  · refine ⟨b,hb.le,?_,?_⟩
    · intro i hi
      unfold Near shift
      split <;> omega
    · intro i hi j hj
      unfold Near shift Pair
      split_ifs <;> constructor <;> intro q <;> grind
  · refine ⟨a,ha.le,?_,?_⟩
    · intro i hi
      unfold Near shift
      split <;> omega
    · intro i hi j hj
      unfold Near shift Pair
      split_ifs <;> constructor <;> intro q <;> grind
  · refine ⟨n,le_rfl,?_,?_⟩
    · intro i hi
      unfold Near shift
      rw [ite_eq_left hi]
      grind
    · intro i hi j hj
      unfold Near shift Pair
      rw [ite_eq_left hi, ite_eq_left hj]
      grind
  · refine ⟨n,le_rfl,?_,?_⟩
    · intro i hi
      unfold Near shift
      rw [ite_eq_left hi]
      grind
    · intro i hi j hj
      unfold Near shift Pair
      rw [ite_eq_left hi, ite_eq_left hj]
      grind

def rotate (n r i : ℕ) := if i < r then i+n-r else i-r

theorem rotate_zero (n r : ℕ) : rotate n r r = 0 := by simp [rotate]

theorem rotate_bound {n r i : ℕ} (h : i < n) : rotate n r i < n := by
  unfold rotate; split <;> omega

theorem rotate_inj {n r i j : ℕ} (hr : r < n) (hi : i < n) (hj : j < n)
    (h : rotate n r i = rotate n r j) : i = j := by
  unfold rotate at h
  split_ifs at h <;> omega

theorem rotate_near {n r i j : ℕ} (hr : r < n) (hi : i < n) (hj : j < n) :
    Near n (rotate n r i) (rotate n r j) ↔ Near n i j := by
  unfold Near rotate
  split_ifs <;> grind

theorem rotate_four {n r i j k l : ℕ} (hr : r < n) (_hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (a : rotate n r i < rotate n r j) (b : rotate n r j < rotate n r k)
    (c : rotate n r k < rotate n r l) :
    (i < j ∧ j < k ∧ k < l) ∨ (j < k ∧ k < l ∧ l < i) ∨
    (k < l ∧ l < i ∧ i < j) ∨ (l < i ∧ i < j ∧ j < k) := by
  unfold rotate at *
  split_ifs at * <;> omega

end Oct.Motion.Number
