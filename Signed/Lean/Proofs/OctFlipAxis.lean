import MarkedFlipRun
import MarkedConvexPositive

/-! A flip chosen at a collinear face persists on a whole
neighbourhood of weakly oriented drawings. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Marked
open Finset Filter Oct.Motion
open Oct.Extremal (dev)
open scoped Classical Topology

def readAt (r : XY) (x : Plane) := Lattice.det r x.pt

theorem readAt_line (r : XY) (x y : Plane) (t : ℝ) :
    readAt r (line x y t) = (1-t) * readAt r x + t * readAt r y := by
  simp [readAt,line,Lattice.det]
  ring

theorem readInside {r : XY} {x y : Plane} {t : ℝ}
    (h : readAt r x < readAt r y) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    readAt r (line x y t) ∈ Set.Ioo (readAt r x) (readAt r y) := by
  rw [readAt_line]
  constructor
  · linarith only [mul_pos ht.1 (sub_pos.mpr h)]
  · linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h)]

theorem readBetween {r : XY} {x y z : Plane} (h : turn x y z = 0)
    (inside : readAt r z ∈ Set.Ioo (readAt r x) (readAt r y)) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, z = line x y t := by
  have lt := inside.1.trans inside.2
  obtain ⟨t,rfl⟩ := on_line (fun e => lt.ne (congrArg (readAt r) e)) h
  refine ⟨t,⟨?_,?_⟩,rfl⟩
  · apply pos_of_mul_pos_left _ (sub_pos.mpr lt).le
    have g := inside.1
    rw [readAt_line] at g
    linarith only [g]
  · apply sub_pos.mp
    apply pos_of_mul_pos_left _ (sub_pos.mpr lt).le
    have g := inside.2
    rw [readAt_line] at g
    linarith only [g]

theorem readPair {x y : Plane} (ne : x ≠ y) : ∃ r, readAt r x < readAt r y := by
  refine ⟨(y.pt.2-x.pt.2, x.pt.1-y.pt.1),?_⟩
  change (y.pt.2-x.pt.2)*x.pt.2-(x.pt.1-y.pt.1)*x.pt.1 <
    (y.pt.2-x.pt.2)*y.pt.2-(x.pt.1-y.pt.1)*y.pt.1
  by_cases eq : y.pt.1=x.pt.1
  · have diff : y.pt.2 ≠ x.pt.2 := fun e => ne (Plane.ext (Prod.ext eq.symm e.symm))
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr diff), sq_nonneg (y.pt.1-x.pt.1)]
  · linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr eq), sq_nonneg (y.pt.2-x.pt.2)]

theorem readOff {x y z : Plane} (ne : turn x y z ≠ 0) :
    ∃ r, readAt r z ∈ Set.Ioo (readAt r x) (readAt r y) := by
  let a := z.pt - (line x y (1/2)).pt
  have d : readAt a y - readAt a x = -turn x y z := by
    simp [a,readAt,turn,Lattice.det,line]
    ring
  have mid : readAt a z = (readAt a x + readAt a y)/2 := by
    simp [a,readAt,Lattice.det,line]
    ring
  rcases lt_or_gt_of_ne ne with neg|pos
  · refine ⟨a,?_⟩
    constructor <;> linarith only [d,mid,neg]
  · have flip (w) : readAt (-a) w = -readAt a w := by
      simp [readAt,Lattice.det]
      ring
    refine ⟨-a,?_⟩
    simp only [flip]
    constructor <;> linarith only [d,mid,pos]

end Oct.Marked
