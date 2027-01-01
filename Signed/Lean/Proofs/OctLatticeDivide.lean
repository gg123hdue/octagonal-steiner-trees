import OctLatticeLevel

/-!
Compatibility of two terminal sets at one common point is equivalent to ordinary MST additivity.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

/-- A cut at one common terminal, with both sides still nontrivial. -/
structure Divide (s l r : Finset Plane) (v : Plane) : Prop where
  cover : l ∪ r = s
  joint : l ∩ r = {v}
  left : 2 ≤ l.card
  right : 2 ≤ r.card

/-- The two sides use their own internal bottleneck closures. -/
def Compatible (l r : Finset Plane) (v : Plane) : Prop :=
  ∀ x ∈ l, ∀ y ∈ r, max (level l x v) (level r v y) ≤ dist x y

variable {s l r : Finset Plane} {v : Plane}

theorem Compatible.flip (h : Compatible l r v) : Compatible r l v := by
  intro a ha b hb
  rw [(ultra r).symm a v,(ultra l).symm v b,max_comm,dist_comm]
  exact h b hb a ha

namespace Divide
variable (d : Divide s l r v)
include d

theorem flip : Divide s r l v :=
  ⟨by rw [union_comm,d.cover],by rw [inter_comm,d.joint],d.right,d.left⟩

theorem both : v ∈ l ∧ v ∈ r := mem_inter.mp (by rw [d.joint];simp)

theorem lc : l ⊆ s := by rw [← d.cover]; exact subset_union_left
theorem rc : r ⊆ s := d.flip.lc

theorem sizes : l.card + r.card = s.card + 1 := by
  have h := card_union_add_card_inter l r
  rw [d.cover,d.joint,card_singleton] at h
  exact h.symm

theorem smaller : l.card < s.card ∧ r.card < s.card := by
  have a := d.left
  have b := d.right
  have c := d.sizes
  omega

theorem either {x : Plane} (hx : x ∈ s) : x ∈ l ∨ x ∈ r := mem_union.mp (by rwa [d.cover])

theorem one_side (h : Compatible l r v) (x : Plane) (hx : x ∈ l)
    (y : Plane) (hy : y ∈ s) : level l x (if y ∈ l then y else v) ≤ level s x y := by
  let f := fun z : Plane => if z ∈ l then z else v
  have comp (a : Plane) (ha : a ∈ s) (b : Plane) (hb : b ∈ s) :
      level l (f a) (f b) ≤ dist a b := by
    by_cases u : a ∈ l <;> by_cases w : b ∈ l <;> simp only [f,u,w,ite_true,ite_false]
    · exact under u w
    · exact (le_max_left _ _).trans (h a u b ((d.either hb).resolve_left w))
    · rw [(ultra l).symm,dist_comm]
      exact (le_max_left _ _).trans (h b w a ((d.either ha).resolve_left u))
    · rw [(ultra l).self]
      exact dist_nonneg
  have low := maximal (Transfer.pull (ultra l) f) comp (d.lc hx) hy
  rw [show f x = x from ite_eq_left hx] at low
  exact low

theorem project (h : Compatible l r v) (x : Plane) (hx : x ∈ l)
    (y : Plane) (hy : y ∈ l) : level s x y = level l x y := by
  have a := d.one_side h x hx y (d.lc hy)
  rw [ite_eq_left hy] at a
  exact le_antisymm (restrict d.lc hx hy) a

theorem across_left (h : Compatible l r v) (x : Plane) (hx : x ∈ l)
    (y : Plane) (hy : y ∈ r) : level s x v ≤ level s x y := by
  have a := d.one_side h x hx y (d.rc hy)
  have cut : (if y ∈ l then y else v) = v := by
    split
    · rename_i k
      exact mem_singleton.mp (show y ∈ ({v} : Finset Plane) by
        rw [← d.joint];exact mem_inter.mpr ⟨k,hy⟩)
    rfl
  rw [cut,← d.project h _ hx _ d.both.1] at a
  exact a

theorem cross (h : Compatible l r v) (x : Plane) (hx : x ∈ l)
    (y : Plane) (hy : y ∈ r) :
    level s x y = max (level s x v) (level s v y) := by
  refine le_antisymm ((ultra s).tri _ _ _) (max_le (d.across_left h x hx y hy) ?_)
  rw [(ultra s).symm v,(ultra s).symm x]
  exact d.flip.across_left h.flip y hy x hx

theorem restrict_cost (h : Compatible l r v) : MST.mass (level s) l = terminalPrice l := by
  rw [← price]
  refine le_antisymm (Transfer.monotone (ultra s) (ultra l)
    (fun _ hx _ hy => restrict d.lc hx hy)) ?_
  exact Transfer.monotone (ultra l) (ultra s) (fun _ hx _ hy => (d.project h _ hx _ hy).ge)

theorem cost (h : Compatible l r v) : terminalPrice s = terminalPrice l + terminalPrice r := by
  have c := MST.split_sufficiency (ultra s) d.both.1 d.both.2 (d.cross h)
  rw [d.cover,price,d.restrict_cost h,d.flip.restrict_cost h.flip] at c
  exact c

theorem weak_left : MST.mass (level s) l ≤ terminalPrice l := by
  rw [← price]
  exact Transfer.monotone (ultra s) (ultra l) (fun _ hx _ hy => restrict d.lc hx hy)

theorem weak : terminalPrice s ≤ MST.mass (level s) l + MST.mass (level s) r := by
  have c := MST.split_le (ultra s) d.both.1 d.both.2
  rwa [d.cover,price] at c

theorem subadditive : terminalPrice s ≤ terminalPrice l + terminalPrice r :=
  d.weak.trans (add_le_add d.weak_left d.flip.weak_left)

theorem compatible (eq : terminalPrice s = terminalPrice l + terminalPrice r) :
    Compatible l r v := by
  have exact_cost : MST.mass (level s) (l ∪ r) =
      MST.mass (level s) l + MST.mass (level s) r := by
    rw [d.cover,price]
    linarith only [d.weak,d.weak_left,d.flip.weak_left,eq]
  have a := Transfer.rigid (ultra s) (ultra l) (s:=l)
    (fun _ hx _ hy => restrict d.lc hx hy) (by rw [price];linarith only [d.weak,d.flip.weak_left,eq])
  have b := Transfer.rigid (ultra s) (ultra r) (s:=r)
    (fun _ hx _ hy => restrict d.rc hx hy) (by rw [price];linarith only [d.weak,d.weak_left,eq])
  intro x hx y hy
  rw [← a _ hx _ d.both.1,← b _ d.both.2 _ hy,
    ← MST.split_necessity (ultra s) d.both.1 d.both.2 exact_cost hx hy]
  exact under (d.lc hx) (d.rc hy)

end Divide

end Assembly

end
end Oct.Lattice
