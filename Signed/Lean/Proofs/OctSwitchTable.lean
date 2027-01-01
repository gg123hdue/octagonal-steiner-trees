import OctSwitchBoard

/-! An exact, finite check of the three local incidence tables in the periodic strip. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Oct.Switch
open Finset
open scoped Classical

def strip : Finset Grid :=
  {(0,0),
    (1,0),
    (2,0),
    (6,0),
    (7,0),
    (0,1),
    (1,1),
    (2,1),
    (5,1),
    (6,1),
    (7,1),
    (0,2),
    (1,2),
    (2,2),
    (3,2),
    (4,2),
    (5,2),
    (6,2),
    (7,2),
    (0,3),
    (1,3),
    (2,3),
    (3,3),
    (4,3),
    (5,3),
    (0,4),
    (1,4),
    (2,4),
    (3,4),
    (4,4)}
def residue (i : Grid) : Grid := (i.1%8,i.2)
def Fits (S : Finset Grid) := ∀ i ∈ S, residue i ∈ strip
instance (S : Finset Grid) : Decidable (Fits S) := by unfold Fits;infer_instance

theorem fits_step (i : Grid) : residue (τ i) ∈ strip ↔ residue i ∈ strip := by
  have test : ∀ j ∈ strip, residue (τ j) ∈ strip := by decide
  have go (j : Grid) (m : residue j ∈ strip) : residue (τ j) ∈ strip := by
    have e : residue (τ j) = residue (τ (residue j)) := by
      simp only [residue,τ,Int.add_emod,Int.emod_emod]
    rw [e];exact test _ m
  refine ⟨fun h => ?_,go _⟩
  have e : residue (τ (τ i)) = residue i := by simp only [residue,τ,Prod.mk.injEq];omega
  rw [← e];exact go _ h

theorem fits_board (k : ℕ) : Fits (board k) := by
  have h : Fits (pair ∪ bridge false) := by decide
  induction k with
  | zero => exact fun i m => h _ (mem_union_left _ m)
  | succ k ih =>
    intro i m
    rw [board,mem_union] at m
    rcases m with m|m
    · exact h _ m
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact (fits_step j).mpr (ih _ hj)

def through (i : Grid) : List (Finset Grid) :=
  let x := i.1
  let y := i.2
  [rect x y,rect (x-1) y,rect x (y-1),rect (x-1) (y-1),rect x (y-2),rect (x-1) (y-2),
    tilt x y,tilt (x-1) y,tilt (x+1) (y-1),tilt x (y-1),tilt (x+2) (y-2),tilt (x+1) (y-2)]

theorem table_A : ∀ S ∈ through (0,3), Fits S → S = rect 0 2 ∨ S = rect 0 1 := by decide
theorem table_B : ∀ S ∈ through (2,1), Fits S → S = rect 1 0 ∨ S = rect 1 1 := by decide
theorem table_M : ∀ S ∈ through (3,2), Fits S →
    S = bridge false ∨ S = bridge true ∨ S = tilt 2 2 ∨ S = rect 3 2 := by decide

end Oct.Switch
#print axioms Oct.Switch.table_A
#print axioms Oct.Switch.table_B
#print axioms Oct.Switch.table_M
