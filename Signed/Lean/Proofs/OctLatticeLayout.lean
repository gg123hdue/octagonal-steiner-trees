import OctLatticeBlock
import OctLatticePartition

/-!
A cost-free recursive formulation of the incidence tree and route test, and sufficiency.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

abbrev Matrix := Plane → Plane → ℝ

/-- A recursive evaluation of the maximum scale along a route. The value off
the assembled terminal set is immaterial. -/
def fuse (l : Finset Plane) (v : Plane) (A B : Matrix) (x y : Plane) : ℝ :=
  if x ∈ l then
    if y ∈ l then A x y else max (A x v) (B v y)
  else
    if y ∈ l then max (B x v) (A v y) else B x y

/-- Binary form of the block-incidence tree condition, with the explicit
cross-pair test at the joint. This definition uses no optimized tree cost. -/
inductive Layout : Finset Plane → Matrix → List Block → Prop
  | one (b : Block) : Layout b.sites b.threshold [b]
  | join {s l r : Finset Plane} {v : Plane} {A B : Matrix} {P Q : List Block}
      (d : Divide s l r v)
      (left : Layout l A P) (right : Layout r B Q)
      (test : ∀ x ∈ l, ∀ y ∈ r, max (A x v) (B v y) ≤ dist x y) :
      Layout s (fuse l v A B) (P++Q)

def Built (s : Finset Plane) := ∃ A P, Layout s A P

variable {s l r : Finset Plane} {v : Plane} {A B : Matrix} {P Q : List Block}

def Tracks (s : Finset Plane) (A : Matrix) :=
  ∀ x ∈ s, ∀ y ∈ s, level s x y = A x y

theorem Divide.valid (d : Divide s l r v) (a : Tracks l A) (b : Tracks r B)
    (test : ∀ x ∈ l, ∀ y ∈ r, max (A x v) (B v y) ≤ dist x y) :
    Compatible l r v := by
  intro x hx y hy
  rw [a _ hx _ d.both.1,b _ d.both.2 _ hy]
  exact test _ hx _ hy

theorem Divide.tracks (d : Divide s l r v) (a : Tracks l A) (b : Tracks r B)
    (h : Compatible l r v) : Tracks s (fuse l v A B) := by
  intro x hx y hy
  unfold fuse
  by_cases u : x ∈ l
  · rw [ite_eq_left u]
    by_cases w : y ∈ l
    · rw [ite_eq_left w,d.project h _ u _ w,a _ u _ w]
    have k := (d.either hy).resolve_left w
    rw [ite_eq_right w,d.cross h _ u _ k,d.project h _ u _ d.both.1,
      d.flip.project h.flip _ d.both.2 _ k,a _ u _ d.both.1,b _ d.both.2 _ k]
  have j := (d.either hx).resolve_left u
  rw [ite_eq_right u]
  by_cases w : y ∈ l
  · rw [ite_eq_left w,d.flip.cross h.flip _ j _ w,d.flip.project h.flip _ j _ d.both.2,
      d.project h _ d.both.1 _ w,b _ j _ d.both.2,a _ d.both.1 _ w]
  have k := (d.either hy).resolve_left w
  rw [ite_eq_right w,d.flip.project h.flip _ j _ k,b _ j _ k]

namespace Layout

theorem tracks (h : Layout s A P) : Tracks s A := by
  induction h with
  | one b => exact b.level_eq
  | join d _ _ test a b => exact d.tracks a b (d.valid a b test)

theorem equality (h : Layout s A P) : Exact s := by
  induction h with
  | one b => exact b.exact_cost
  | join d l r test a b => exact d.sufficient (d.valid l.tracks r.tracks test) a b

theorem price (h : Layout s A P) : terminalPrice s = 5 * (P.map Block.scale).sum := by
  induction h with
  | one b => simp [b.price_eq]
  | join d l r test a b =>
    rw [d.cost (d.valid l.tracks r.tracks test),a,b,List.map_append,List.sum_append,mul_add]

theorem size (h : Layout s A P) : 0 < P.length ∧ s.card = 5 * P.length + 1 := by
  induction h with
  | one b => simp [b.card]
  | join d _ _ _ a b =>
    rw [List.length_append]
    have := d.sizes
    omega

theorem network (h : Layout s A P) : Network s (P.flatMap Block.rods) := by
  induction h with
  | one b => simpa using b.network
  | join d _ _ _ a b => rw [List.flatMap_append]; exact d.join a b

theorem realize (h : Layout s A P) :
    weight dist (P.flatMap Block.rods) = steiner dist s := by
  induction h with
  | one b => simpa using b.realize
  | join d l r test a b =>
    have eq := (Layout.join d l r test).equality
    have u := l.equality
    have w := r.equality
    unfold Exact at eq u w
    rw [List.flatMap_append,weight_append,a,b,eq,d.cost (d.valid l.tracks r.tracks test),
      u,w,mul_add]

end Layout

theorem Built.join (u : Built l) (w : Built r) (d : Divide s l r v)
    (h : Compatible l r v) : Built s := by
  obtain ⟨A,P,a⟩ := u
  obtain ⟨B,Q,b⟩ := w
  refine ⟨_,_,Layout.join d a b ?_⟩
  intro x hx y hy
  rw [← a.tracks _ hx _ d.both.1,← b.tracks _ d.both.2 _ hy]
  exact h _ hx _ hy

theorem Built.sufficient (h : Built s) : Exact s := by
  obtain ⟨_,_,h⟩ := h
  exact h.equality

end Assembly

end
end Oct.Lattice
