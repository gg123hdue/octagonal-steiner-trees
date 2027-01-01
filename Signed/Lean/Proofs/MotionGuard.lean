import MotionBoundary

/-! The guard depends only on the pre-quotient circular order. Both
orientations of mark pairs are included. For a mixed pair we record
the marked endpoint first. In particular no exposed mixed side is a test. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Guard

variable {V : Type}

def Arc (r : V → ℕ) (i j k : V) : Prop :=
  (r i < r j ∧ r j < r k) ∨ (r j < r k ∧ r k < r i) ∨ (r k < r i ∧ r i < r j)

def Test (A : Finset V) (r : V → ℕ) (i j : V) : Prop :=
  i ∈ A ∧ i ≠ j ∧ (j ∈ A ∨
    (∃ k ∈ A, Arc r i k j) ∧ (∃ k ∈ A, Arc r j k i))

open scoped Classical in
def tests [Fintype V] (A : Finset V) (r : V → ℕ) : Finset (V × V) :=
  Finset.univ.filter fun e => Test A r e.1 e.2

@[simp] theorem mem_tests [Fintype V] {A : Finset V} {r : V → ℕ} {i j : V} :
    (i,j) ∈ tests A r ↔ Test A r i j := by
  classical
  simp [tests]

theorem nonempty [Fintype V] {A : Finset V} (h : 1 < A.card) (r : V → ℕ) :
    (tests A r).Nonempty := by
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp h
  exact ⟨(i,j),mem_tests.mpr ⟨hi,ne,Or.inl hj⟩⟩

theorem no_mixed {A : Finset V} {r : V → ℕ} {n : ℕ} {i j : V}
    (bound : ∀ i, r i < n) (near : Number.Near n (r i) (r j))
    (free : j ∉ A) : ¬ Test A r i j := by
  rintro ⟨_,_,h|⟨⟨k,_,u⟩,⟨l,_,v⟩⟩⟩
  · exact free h
  have bk := bound k
  have bl := bound l
  unfold Number.Near at near
  unfold Arc at u v
  omega

variable {M K : Type} [Fintype M] [Fintype K] [DecidableEq M] [DecidableEq K]
  {T : Mesh (Labels M K)}

theorem omits {c : T.Cycle} (h : T.ExactSides c) :
    Layout.Omits T (tests (marked M K) c.r) := by
  intro i j side hi hj
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  rw [mem_tests,mem_tests]
  exact ⟨no_mixed c.bound ((h i j ne).mp side) hj, fun a => hj a.1⟩

end Oct.Motion.Guard
