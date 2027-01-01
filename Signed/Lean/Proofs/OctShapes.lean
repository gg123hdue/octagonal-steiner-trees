import OctPrice
import Mathlib.Data.Fintype.Powerset

/-! A finite family of trees with exact induced-edge capacity. The
oriented pair (x,y) records attachment of the new vertex x to y. -/
set_option autoImplicit false
noncomputable section
namespace Oct.MST
open Finset

variable {I : Type*} [DecidableEq I] {s : Finset I} {T : Finset (I × I)}

inductive Shape : Finset I → Finset (I × I) → Prop
  | nil : Shape ∅ ∅
  | point (x : I) : Shape {x} ∅
  | edge {s : Finset I} {T : Finset (I × I)} {x y : I} (old : Shape s T) (fresh : x ∉ s)
      (attached : y ∈ s) : Shape (insert x s) (insert (x,y) T)

theorem Shape.ends (h : Shape s T) (a : I × I) (ha : a ∈ T) :
    a.1 ∈ s ∧ a.2 ∈ s ∧ a.1 ≠ a.2 := by
  induction h with
  | nil | point => simp at ha
  | @edge s T x y _ hx hy ih =>
    rcases mem_insert.mp ha with rfl|hp
    · exact ⟨mem_insert_self _ _,mem_insert_of_mem hy,fun e : x = y => hx (e.symm ▸ hy)⟩
    obtain ⟨h₁,h₂,h₃⟩ := ih hp
    exact ⟨mem_insert_of_mem h₁,mem_insert_of_mem h₂,h₃⟩

theorem Shape.fresh (h : Shape s T) {x y : I} (hx : x ∉ s) : (x,y) ∉ T :=
  fun e => hx (h.ends _ e).1

theorem Shape.count (h : Shape s T) : T.card = s.card - 1 := by
  induction h with
  | nil | point => simp
  | @edge s T x y e hx hy ih =>
    rw [card_insert_of_notMem (e.fresh hx),card_insert_of_notMem hx]
    have : 0 < s.card := card_pos.mpr ⟨_,hy⟩
    omega

def within (U : Finset I) (a : I × I) := a.1 ∈ U ∧ a.2 ∈ U

instance (U : Finset I) : DecidablePred (within U) :=
  fun a => inferInstanceAs (Decidable (a.1 ∈ U ∧ a.2 ∈ U))

theorem Shape.subcount (h : Shape s T) (U : Finset I) :
    (T.filter (within U)).card ≤ (s ∩ U).card - 1 := by
  induction h with
  | nil | point => simp
  | @edge s T x y e hx hy ih =>
    rw [filter_insert]
    by_cases hxy : within U (x,y)
    · rw [ite_eq_left hxy,card_insert_of_notMem (fun h' => e.fresh hx (mem_filter.mp h').1)]
      have mx : x ∈ U := hxy.1
      have my : y ∈ U := hxy.2
      have hc : 0 < (s ∩ U).card := card_pos.mpr ⟨_,mem_inter.mpr ⟨hy,my⟩⟩
      rw [insert_inter_of_mem mx,card_insert_of_notMem
        (fun h' => hx (mem_inter.mp h').1)]
      omega
    · rw [ite_eq_right hxy]
      apply ih.trans
      exact Nat.sub_le_sub_right (card_le_card (inter_subset_inter (subset_insert _ _)
        (Subset.refl U))) _

def weight (d : I → I → ℝ) (T : Finset (I × I)) := ∑ a ∈ T, d a.1 a.2

theorem Shape.toCost (h : Shape s T) (d : I → I → ℝ) : TreeCost d s (weight d T) := by
  unfold weight
  induction h with
  | nil => rw [sum_empty]; exact TreeCost.nil
  | point => rw [sum_empty]; exact TreeCost.point _
  | @edge s T x y e hx hy ih =>
    rw [sum_insert (e.fresh hx)]
    exact ih.edge hx hy

theorem TreeCost.shape {d : I → I → ℝ} {w : ℝ} (h : TreeCost d s w) :
    ∃ T, Shape s T ∧ weight d T = w := by
  induction h with
  | nil => exact ⟨_, .nil, by simp [weight]⟩
  | point x => exact ⟨_, .point x, by simp [weight]⟩
  | @edge s x y _ _ hx hy ih =>
    obtain ⟨T,e,rfl⟩ := ih
    exact ⟨_, e.edge hx hy, by simp [weight, sum_insert (e.fresh hx)]⟩

end Oct.MST
