import OctLatticeGermHigh

/-!
Lifting a chord back to a point that may have been displaced by projection.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Germ

open Finset Marked
open Motion (XY Mesh mix)
open Motion.Tilt (base)
open Extremal (dev)
open Smooth (G)
open scoped Classical

variable {V W : Type} [DecidableEq V] [DecidableEq W] {D C L R : Complex V}
    {E : Complex W} {p : V → XY} {q : W → XY}

namespace Forked
variable (F : Forked D L R p) {u v : Point D} {z x : Label D}

theorem nul (h : F.Kept u) : gauge D p u (F.left.up (F.left.pr u)) = 0 :=
  F.ok.test_zero (F.zero h)

theorem residual (u : Point D) :
    gauge D p u (F.left.up (F.left.pr u)) ≤ gauge R p (F.right.pr u) (pt F.right.pole) := by
  by_cases k : F.Kept u
  · exact (F.nul k).trans_le (F.right.ok.test.nn _ _)
  have d := F.rev.nul ((F.disj u).resolve_left k)
  rw [F.forget k,show F.left.up (pt F.left.pole) = F.right.up (pt F.right.pole) from
    congrArg pt F.root]
  exact (F.ok.test.tri u (F.right.up (F.right.pr u)) _).trans
    ((add_le_add d.le (F.right.test _ _)).trans_eq (zero_add _))

theorem lift_chord (h : F.Kept u) {w : Point L} (s : Chord p w (F.left.pr u)) :
    Chord p (F.left.up w) u := by
  refine le_antisymm ((F.ok.test.tri _ (F.left.up (F.left.pr u)) _).trans ?_) (lower F.ok _ _)
  rw [F.ok.test.sym _ u,F.nul h,add_zero,F.left.coords,←F.kept_coord h]
  exact (F.left.test _ _).trans_eq s

theorem early_test (h : F.Kept u) (k : Chord p v u)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (e : coord p (F.left.pr v)-coord p u = t • (coord p v - coord p u)) :
    gauge D p v (F.left.up (F.left.pr v)) ≤
      (1-t) * G 0 (coord p v-coord p u) := by
  have r := F.tests v u
  have a := (F.chord k).1
  have w : gauge R p (F.right.pr u) (pt F.right.pole) = 0 := F.right.ok.test_zero h
  rw [Chord,F.kept_coord h,e,Smooth.G_smul,abs_of_nonneg ht.1] at a
  rw [a,show gauge D p v u = _ from k] at r
  have s := (F.residual v).trans (F.right.ok.test.tri _ (F.right.pr u) _)
  rw [w,add_zero] at s
  linarith

end Forked

end Germ

end
end Oct.Lattice
