import OctHausMinimum
import Mathlib.Order.Interval.Set.Infinite

/-! Padding on the very same connected set. Only the new sites
move, and they may all be placed next to a designated terminal. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Density
open Marked MST Oct.Lattice Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal

variable {s t : Finset Plane} {C : Set Plane} {x y : Plane} {δ : ℝ}

theorem fresh (c : IsConnected C) (a : x ∈ C) (b : y ∈ C) (e : x ≠ y)
    (d : 0 < δ) (t : Finset Plane) :
    ∃ z ∈ C, z ∉ t ∧ dist x z < δ := by
  have width : 0 < min δ (dist x y) := lt_min d (dist_pos.mpr e)
  obtain ⟨r,⟨h,g⟩,new⟩ := (Set.Ioo_infinite width).exists_notMem_finset (t.image (dist x))
  have path := c.isPreconnected.intermediate_value a b
    (f:=dist x) (continuous_const.dist continuous_id).continuousOn
  have k : r ∈ Set.Icc (dist x x) (dist x y) :=
    ⟨by rw [dist_self];exact h.le,(lt_min_iff.mp g).2.le⟩
  obtain ⟨z,hz,rfl⟩ := path k
  exact ⟨z,hz,fun i => new (mem_image_of_mem _ i),(lt_min_iff.mp g).1⟩

theorem fill (c : IsConnected C) (sub : ↑s ⊆ C) (two : 2 ≤ s.card)
    (i : x ∈ s) (d : 0 < δ) (n : ℕ) (many : s.card ≤ n) :
    ∃ t : Finset Plane, t.card = n ∧ s ⊆ t ∧ ↑t ⊆ C ∧
      ∀ z ∈ t, z ∉ s → dist x z < δ := by
  obtain ⟨y,j,ne⟩ := exists_mem_ne two x
  induction n, many using Nat.le_induction with
  | base => exact ⟨s,rfl,Subset.rfl,sub,fun _ h k => (k h).elim⟩
  | succ n _ ih =>
    obtain ⟨t,m,h,k,q⟩ := ih
    obtain ⟨z,hz,new,small⟩ := fresh c (sub i) (sub j) ne.symm d t
    refine ⟨insert z t,by rw [card_insert_of_notMem new,m],
      fun _ j => mem_insert_of_mem (h j),?_,?_⟩
    · rw [coe_insert]
      exact Set.insert_subset hz k
    intro w hw hn
    rcases mem_insert.mp hw with rfl|hw
    · exact small
    exact q w hw hn

end Oct.Density
