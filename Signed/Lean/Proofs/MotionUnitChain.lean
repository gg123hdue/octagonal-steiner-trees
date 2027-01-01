import MotionConclusion
import Mathlib.Data.List.Chain

/-! A short combinatorial certificate for the exact terminal price of
a separated list with a unit-length Hamilton path. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Finset
open scoped Classical
namespace Oct.Motion.PlaneLift

def Apart (x y : Plane) := 1 ≤ dist x y
def Touch (x y : Plane) := dist x y = 1

variable {L : List Plane} {s : Finset Plane} {c : ℝ}

theorem distinct (h : L.Pairwise Apart) : L.Nodup :=
  h.imp (by
    intro x y g e
    subst y
    exact one_pos.not_ge (g.trans_eq (dist_self _)))

theorem separated (h : L.Pairwise Apart) :
    ∀ x ∈ L.toFinset, ∀ y ∈ L.toFinset, x ≠ y → 1 ≤ dist x y := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨fst,tail⟩ := List.pairwise_cons.mp h
    intro x hx y hy ne
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl|hx'
    · exact fst y ((List.mem_cons.mp (List.mem_toFinset.mp hy)).resolve_left ne.symm)
    rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl|hy'
    · rw [dist_comm]; exact fst x hx'
    exact ih tail _ (List.mem_toFinset.mpr hx') _ (List.mem_toFinset.mpr hy') ne

theorem tree_floor (t : TreeCost dist s c)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ dist x y) :
    (s.card : ℝ) - 1 ≤ c := by
  induction t with
  | nil => simp
  | point => simp
  | @edge s x y w _ fresh hy ih =>
    have sub : s ⊆ insert x s := subset_insert _ _
    have low := ih (fun a ha b hb => h a (sub ha) b (sub hb))
    have one := h _ (mem_insert_self x s) _ (sub hy) (by rintro rfl; contradiction)
    rw [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    linarith

theorem chain_cost (h : L.Nodup) (path : L.IsChain Touch) (ne : L ≠ []) :
    TreeCost dist L.toFinset ((L.length:ℝ)-1) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    cases L with
    | nil => simpa using (TreeCost.point (d:=dist) a)
    | cons b L =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
      obtain ⟨one,p⟩ := List.isChain_cons_cons.mp path
      have t := (ih rest p (by simp)).edge
        (show a ∉ (b::L).toFinset by simpa only [List.mem_toFinset] using fresh)
        (show b ∈ (b::L).toFinset by simp)
      have e : dist a b = 1 := one
      rw [List.toFinset_cons]
      convert t using 1
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,e]
      ring

theorem chain_price (far : L.Pairwise Apart) (path : L.IsChain Touch) (ne : L ≠ []) :
    terminalPrice L.toFinset = (L.length:ℝ)-1 := by
  have opt := terminal_minimum L.toFinset
  have once := distinct far
  refine le_antisymm (opt.2 (chain_cost once path ne)) ?_
  simpa only [List.toFinset_card_of_nodup once] using tree_floor opt.1 (separated far)

end Oct.Motion.PlaneLift
