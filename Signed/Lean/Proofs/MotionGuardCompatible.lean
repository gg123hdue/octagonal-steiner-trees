import MotionGuardWalk
import MotionTiltBonus

/-! Descent of the marked-pair and mixed guard tests through
arbitrary weak threads, including reversals of a chosen cycle. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST
namespace Oct.Motion
namespace Guard
open Number

variable {V : Type}

theorem rotate_arc {s : V → ℕ} {n r : ℕ} (hr : r < n) (hs : ∀ i, s i < n)
    (i j k : V) : Arc (fun i => rotate n r (s i)) i j k ↔ Arc s i j k := by
  have a := hs i
  have b := hs j
  have c := hs k
  simp only [Arc,rotate]
  split_ifs <;> omega

theorem reflect_arc {s v : V → ℕ} {n : ℕ} (hs : ∀ i, s i < n)
    (h : ∀ i, Reflect n (s i) (v i)) (i j k : V) :
    Arc v i j k ↔ Arc s k j i := by
  have a := hs i
  have b := hs j
  have c := hs k
  have l := h i
  have m := h j
  have r := h k
  unfold Reflect at l m r
  unfold Arc
  omega

variable [DecidableEq V] [Fintype V] {T U : Mesh V}
    {c : T.Cycle} {d : U.Cycle}

theorem same_tests (A : Finset V) (keep : KeepsBoundary T.faces U.faces)
    (hc : T.ExactSides c) (hd : U.ExactSides d) :
    tests A d.r = tests A c.r := by
  ext ⟨i,j⟩
  rw [mem_tests,mem_tests]
  obtain ⟨r,hr,u|v⟩ := compare i keep hc hd
  · have eq : ∀ x y z, Arc d.r x y z ↔ Arc c.r x y z := by
      intro x y z
      rw [← rotate_arc hr d.bound]
      simp only [u]
    simp only [Test,eq]
  · have flip : ∀ x y z, Arc d.r x y z ↔ Arc c.r z y x :=
      fun x y z => (rotate_arc hr d.bound x y z).symm.trans
        (reflect_arc c.bound v x y z)
    simp only [Test,flip]
    tauto

end Guard
namespace Tilt

variable {V : Type} [DecidableEq V] [Fintype V]

theorem guard_compatible (A : Finset V) (h : 1 < A.card)
    (c : ∀ T : Mesh V, T.Cycle) (sides : ∀ T : Mesh V, T.ExactSides (c T)) :
    Compatible (fun T => Reward.guard T A h (c T)) := by
  intro T U p link
  have eq := Guard.same_tests A link.same.boundary (sides T) (sides U)
  constructor
  · change least (Oct.MST.bottle (base U p)) _ (Guard.nonempty h (c U).r) = least (Oct.MST.bottle (base T p)) _ (Guard.nonempty h (c T).r)
    simp only [thread_base link,eq]
  · intro n
    change least (Oct.MST.bottle (U.delta n p)) _ (Guard.nonempty h (c U).r) = least (Oct.MST.bottle (T.delta n p)) _ (Guard.nonempty h (c T).r)
    simp only [thread_delta link,eq]

end Tilt
end Oct.Motion
