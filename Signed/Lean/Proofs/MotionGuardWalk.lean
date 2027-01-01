import MotionGuard
import MotionTiltThread

/-! The guard is independent of the choice of a circular enumeration,
including when the mesh comes from a weak flip. One-sided preservation
of the exposed sides already determines the cycle up to reversal. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Guard
open Number

def Reflect (n i j : ℕ) := (i = 0 ∧ j = 0) ∨ (0 < i ∧ i+j = n)

theorem walk {n : ℕ} {f : ℕ → ℕ} (zero : f 0 = 0) (bound : ∀ i, f i < n)
    (step : ∀ i, i+1 < n → Near n (f i) (f (i+1)))
    (inj : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j) :
    (∀ i < n, f i = i) ∨ (∀ i < n, Reflect n i (f i)) := by
  by_cases first : f 1 = 1
  · left
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      rcases i with _|(_|i)
      · exact zero
      · exact first
      have a := ih i (by omega) (by omega)
      have b := ih (i+1) (by omega) (by omega)
      have c : Near n (f (i+1)) (f (i+2)) := step (i+1) hi
      have e := inj (i+2) hi i (by omega) (by omega)
      have z := inj (i+2) hi 0 (by omega) (by omega)
      change f (i+2) = i+2
      unfold Near at c
      omega
  · right
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      rcases i with _|(_|i)
      · exact Or.inl ⟨rfl,zero⟩
      · have c : Near n (f 0) (f 1) := step 0 hi
        change Reflect n 1 (f 1)
        unfold Near at c
        unfold Reflect
        omega
      have a := ih i (by omega) (by omega)
      have b := ih (i+1) (by omega) (by omega)
      have c : Near n (f (i+1)) (f (i+2)) := step (i+1) hi
      have e := inj (i+2) hi i (by omega) (by omega)
      have z := inj (i+2) hi 0 (by omega) (by omega)
      unfold Near at c
      have up := bound (i+2)
      change Reflect n (i+2) (f (i+2))
      unfold Reflect at a b ⊢
      omega

variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V}
    {c : T.Cycle} {d : U.Cycle}

omit [Fintype V] in
theorem side {i j : V} (ne : i ≠ j) (keep : KeepsBoundary T.faces U.faces)
    (h : Side T.faces i j) : Side U.faces i j := by
  obtain ⟨f,hf,fi,fj,uniq⟩ := h
  obtain ⟨g,hg,sub,one⟩ := keep.keep {i,j} (by simp [ne])
    ⟨f,hf,Finset.insert_subset fi (Finset.singleton_subset_iff.mpr fj),
      fun t ht st => uniq t ht (st (by simp)) (st (by simp))⟩
  exact ⟨g,hg,sub (by simp),sub (by simp),
    fun t ht u v => one t ht (Finset.insert_subset u (Finset.singleton_subset_iff.mpr v))⟩

theorem compare (root : V) (keep : KeepsBoundary T.faces U.faces)
    (hc : T.ExactSides c) (hd : U.ExactSides d) :
    ∃ r : ℕ, r < Fintype.card V ∧
      ((∀ i, rotate (Fintype.card V) r (d.r i) = c.r i) ∨
      ∀ i, Reflect (Fintype.card V) (c.r i) (rotate (Fintype.card V) r (d.r i))) := by
  let n := Fintype.card V
  let r := d.r (c.order root 0)
  let f := fun i => rotate n r (d.r (c.order root i))
  have hr : r < n := d.bound _
  have zero : f 0 = 0 := rotate_zero _ _
  have step : ∀ i, i+1 < n → Near n (f i) (f (i+1)) := by
    intro i hi
    have lo := c.order_eq root (by omega : i < Fintype.card V)
    have up := c.order_eq root hi
    have ne : c.order root i ≠ c.order root (i+1) := fun eq => by
      rw [eq,up] at lo
      omega
    apply (rotate_near hr (d.bound _) (d.bound _)).mpr
    apply (hd _ _ ne).mp
    apply side ne keep
    apply (hc _ _ ne).mpr
    rw [lo,up]
    exact Or.inl rfl
  have inj : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j := by
    intro i hi j hj ne eq
    have same := d.inj (rotate_inj hr (d.bound _) (d.bound _) eq)
    exact ne ((c.order_eq root hi).symm.trans ((congrArg c.r same).trans (c.order_eq root hj)))
  refine ⟨r,hr,?_⟩
  rcases walk zero (fun i => rotate_bound (d.bound _)) step inj with up|down
  · left
    intro i
    simpa only [f,c.order_surj] using up (c.r i) (c.bound i)
  · right
    intro i
    simpa only [f,c.order_surj] using down (c.r i) (c.bound i)

end Oct.Motion.Guard
