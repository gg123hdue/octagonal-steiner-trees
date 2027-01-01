import MarkedSmoothNet
import MarkedTrial
import OctSmoothStar

/-!
Trivalent force balance in the actual chart of every smooth minimum.
Both the third-direction derivative and the obstruction to a fourth
neighbour come from feasible competitors.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Smooth
variable {X I : Type} [DecidableEq X] [DecidableEq I] [TopologicalSpace X]
  [CompactSpace X] {n : ℕ} {S : Surface X I n} {s : Finset I} {K : List (X × X)}
  {m x y z : X}

omit [TopologicalSpace X] [CompactSpace X] in
theorem Trivalent.no_pair {A : Finset X} (h : Trivalent A K) (many : 3 ≤ A.card)
    (a : x ∈ neighbours K m) : m ∉ A ∨ x ∉ A := by
  by_contra! both
  have small (u v w : X) (hu : u ∈ A) (k : v ∈ neighbours K u) (l : w ∈ neighbours K u) :
      v=w := card_le_one.mp (h.leaf u hu).le _ k _ l
  let P := fun v => v=m ∨ v=x
  have closed (v w : X) (k : w ∈ neighbours K v) : P v → P w := by
    rintro (rfl|rfl)
    · exact Or.inr (small _ _ _ both.1 k a)
    · exact Or.inl (small _ _ _ both.2 k (neighbour_symm a))
  have sub : A ⊆ {m,x} := by
    intro v hv
    have e := h.connected _ (h.marks both.1) _ (h.marks hv) P fun e he =>
      ⟨closed _ _ (mem_neighbours.mpr (Or.inl he)),closed _ _ (mem_neighbours.mpr (Or.inr he))⟩
    exact mem_insert.mpr ((e.mp (Or.inl rfl)).imp_right mem_singleton.mpr)
  have k := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at k
  omega

namespace SmoothNet

theorem balance (h : SmoothNet S s K) (out : m ∉ s.image S.label)
    (a : x ∈ neighbours K m) (b : y ∈ neighbours K m) (c : z ∈ neighbours K m)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    Select.grad n (armVec S m x) + Select.grad n (armVec S m y) +
      Select.grad n (armVec S m z) = 0 := by
  obtain ⟨r,hr,flat⟩ := S.chart m (h.unmarked a out)
  obtain ⟨t,ht,lt,small,sz⟩ := Surface.small_scale (a:=S.d m x+S.d m y) (b:=S.d m z)
    (show 0 < r/3 by linarith)
  rw [mul_add] at small
  have sx := lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg ht.le (S.nonneg m y))) small
  have sy := lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg ht.le (S.nonneg m x))) small
  obtain ⟨u,k⟩ := scaled_tip S (h.positive a) (h.straight a) ht lt sx
  obtain ⟨v,l⟩ := scaled_tip S (h.positive b) (h.straight b) ht lt sy
  obtain ⟨w,j⟩ := scaled_tip S (h.positive c) (h.straight c) ht lt sz
  have eq := h.exactly out a b c xy xz yz
  exact local_balance ⟨hr,flat⟩ k l j ht (h.opt.move_three out eq xy xz yz)
    (h.vec_ne a) (h.vec_ne b) (h.vec_ne c) (h.angles out a b c xy xz yz)

theorem star (h : SmoothNet S s K) (out : m ∉ s.image S.label)
    (a : x ∈ neighbours K m) (b : y ∈ neighbours K m) (c : z ∈ neighbours K m)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    Select.SStar n (Select.normalize n (armVec S m x)) (Select.normalize n (armVec S m y))
      (Select.normalize n (armVec S m z)) (Select.grad n (armVec S m x))
      (Select.grad n (armVec S m y)) (Select.grad n (armVec S m z)) :=
  ⟨Select.normalize_ne n (h.vec_ne a),Select.normalize_ne n (h.vec_ne b),
    Select.normalize_ne n (h.vec_ne c),h.balance out a b c xy xz yz⟩

end SmoothNet
end Oct.Marked
