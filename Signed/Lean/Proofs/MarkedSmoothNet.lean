import MarkedRewire
import MarkedPairTest

/-!
Combine the abstract minimum network with the smooth face metric.
Label cleanliness is a consequence of the split inequalities.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Smooth
variable {X I : Type} [DecidableEq X] [DecidableEq I] [TopologicalSpace X]
  {n : ℕ} {S : Surface X I n} {s : Finset I} {K : List (X × X)} {m x y z : X}

structure SmoothNet (S : Surface X I n) (s : Finset I) (K : List (X × X)) : Prop where
  opt : Optimal S.d (s.image S.label) K
  uncut : Extremal.Uncut S.d S.label s
  many : 3 ≤ s.card

namespace SmoothNet

theorem card (h : SmoothNet S s K) : 3 ≤ (s.image S.label).card := by
  rw [card_image_of_injective _ S.inj];exact h.many

theorem marks (h : SmoothNet S s K) : s.image S.label ⊆ nodes K :=
  h.opt.marks ((show 2 ≤ 3 by decide).trans h.card)

theorem positive (h : SmoothNet S s K) (a : x ∈ neighbours K m) : 0 < S.d m x :=
  S.pos (h.opt.neighbour_ne a)

theorem unmarked (h : SmoothNet S s K) (a : x ∈ neighbours K m)
    (out : m ∉ s.image S.label) : S.Interior m :=
  h.opt.unlabelled (fun _ _ => S.pos) h.uncut (neighbour_node (neighbour_symm a)) out

theorem clear (h : SmoothNet S s K) (a : x ∈ neighbours K m) : S.Clear m x :=
  fun i k => h.opt.clear (fun _ _ => S.pos) h.uncut a i k

variable [CompactSpace X]

theorem straight (h : SmoothNet S s K) (a : x ∈ neighbours K m) : S.Straight m x :=
  S.straight_of_clear (h.opt.neighbour_ne a) (h.clear a)

theorem vec_ne (h : SmoothNet S s K) (a : x ∈ neighbours K m) : armVec S m x ≠ 0 := by
  have e : G n (armVec S m x) = S.d m x := (S.rev (h.straight a)).trans (S.sym _ _)
  intro z
  exact (h.positive a).ne (by rw [← e,z,G_zero])

theorem two (h : SmoothNet S s K) (out : m ∉ s.image S.label)
    (a : x ∈ neighbours K m) (b : y ∈ neighbours K m) (xy : x≠y) :
    Select.Two n (armVec S m x) (armVec S m y) := by
  obtain ⟨r,hr,flat⟩ := S.chart m (h.unmarked a out)
  obtain ⟨t,ht,lt,fx,fy⟩ := Surface.small_scale (a:=S.d m x) (b:=S.d m y)
    (show 0 < r/3 by linarith)
  obtain ⟨u,k⟩ := scaled_tip S (h.positive a) (h.straight a) ht lt fx
  obtain ⟨v,l⟩ := scaled_tip S (h.positive b) (h.straight b) ht lt fy
  exact pair_test ⟨hr,flat⟩ k l ht (h.opt.move_two a b xy)

theorem angles (h : SmoothNet S s K) (out : m ∉ s.image S.label)
    (a : x ∈ neighbours K m) (b : y ∈ neighbours K m) (c : z ∈ neighbours K m)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    Select.Triple (armVec S m x) (armVec S m y) (armVec S m z)
      (Select.grad n (armVec S m x)) (Select.grad n (armVec S m y))
      (Select.grad n (armVec S m z)) :=
  Select.angles (h.vec_ne a) (h.vec_ne b) (h.vec_ne c) (h.two out a b xy)
    (h.two out a c xz) (h.two out b c yz) (h.two out b a xy.symm)
    (h.two out c a xz.symm) (h.two out c b yz.symm)

theorem exactly (h : SmoothNet S s K) (out : m ∉ s.image S.label)
    (a : x ∈ neighbours K m) (b : y ∈ neighbours K m) (c : z ∈ neighbours K m)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : neighbours K m = {x,y,z} := by
  apply Subset.antisymm _ (insert_subset a (insert_subset b (singleton_subset_iff.mpr c)))
  intro w hw
  by_contra no
  simp only [mem_insert,mem_singleton,not_or] at no
  have tri := h.angles out a b c xy xz yz
  exact tri.no_fourth ((h.two out hw a no.1).obtuse (h.vec_ne hw) (h.vec_ne a))
    ((h.two out hw b no.2.1).obtuse (h.vec_ne hw) (h.vec_ne b))
    ((h.two out hw c no.2.2).obtuse (h.vec_ne hw) (h.vec_ne c))

theorem trivalent (h : SmoothNet S s K) : Trivalent (s.image S.label) K := by
  have pos : ∀ x y, x≠y → 0 < S.d x y := fun _ _ => S.pos
  have many := (show 2 ≤ 3 by decide).trans h.card
  refine ⟨h.opt.nonempty pos many,h.marks,h.opt.size pos many,h.opt.connected pos,
    h.opt.leaf pos h.uncut many,?_⟩
  intro m hm out
  obtain ⟨x,y,z,a,b,c,xy,xz,yz⟩ := two_lt_card_iff.mp (h.opt.branch hm out)
  exact card_eq_three.mpr ⟨x,y,z,xy,xz,yz,h.exactly out a b c xy xz yz⟩

end SmoothNet
end Oct.Marked
