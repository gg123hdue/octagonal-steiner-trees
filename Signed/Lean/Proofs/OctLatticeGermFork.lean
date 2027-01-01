import OctLatticeGermTransport

/-!
The two projections at a collapsed gate. A point belongs to a side if its opposite radius vanishes.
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

/-- One half of a seam. The coordinate projection preserves a point unless it
collapses it to the gate. -/
structure Half (D L : Complex V) (p : V → XY) where
  sub : L ⊆ D
  ok : solid L p
  pole : Label L
  lab : Label D → Label L
  pr : Point D → Point L
  mark : ∀ i, pr (pt i) = pt (lab i)

namespace Half
variable (F : Half D L p)
def rad (x : Point D) := δ p (F.pr x) (pt F.pole)
abbrev up := includePoint F.sub
abbrev lift := includeLabel F.sub

theorem nn (x : Point D) : 0 ≤ F.rad x := F.ok.travel.nn _ _

theorem coords (x : Point L) : coord p (F.up x) = coord p x :=
  congrArg Plane.pt (same_development (x:=F.up x) (y:=x) (dev p) rfl)

theorem test (x y : Point L) : gauge D p (F.up x) (F.up y) ≤ gauge L p x y :=
  ((covers_sub F.sub).short (f:=Rounded.ofPlane 0) ((F.ok x y).changeDev _)).2

theorem cost_le (i j : Label L) : cost p (F.lift i) (F.lift j) ≤ cost p i j :=
  ((covers_sub F.sub).short (f:=id) (F.ok (pt i) (pt j))).2

end Half

structure Forked (D L R : Complex V) (p : V → XY) where
  ok : solid D p
  left : Half D L p
  right : Half D R p
  pole : left.pole.val = right.pole.val
  either : ∀ x, left.pr x = pt left.pole ∨ right.pr x = pt right.pole
  reach : ∀ x, δ p x (left.up (left.pr x)) ≤ right.rad x ∧
    δ p x (right.up (right.pr x)) ≤ left.rad x
  sides : ∀ x y, δ p (left.pr x) (left.pr y) + δ p (right.pr x) (right.pr y) ≤ δ p x y
  tests : ∀ x y, gauge L p (left.pr x) (left.pr y) + gauge R p (right.pr x) (right.pr y)
    ≤ gauge D p x y

namespace Forked

def seam {z : V} (h : Seam L R (dev p) z) (l : solid L p) (r : solid R p) :
    Forked (L ∪ R) L R p where
  ok := h.solid l r
  left := ⟨subset_union_left,l,h.lz,h.leftLabel,h.leftPoint,fun i => (h.fixes i).1⟩
  right := ⟨subset_union_right,r,h.rz,h.rightLabel,h.rightPoint,fun i => (h.fixes i).2⟩
  pole := rfl
  either x := by
    change h.leftPoint x = _ ∨ h.rightPoint x = _
    by_cases u : x.val ∈ realization L
    · right; rw [Seam.rightPoint,dite_eq_left u]
    left; rw [Seam.leftPoint,dite_eq_right u]
  reach := h.residual l r
  sides := h.oct_split l r
  tests := h.gauge_split l r

variable (F : Forked D L R p) {u v : Point D} {i j : Label D}

def rev : Forked D R L p :=
  ⟨F.ok,F.right,F.left,F.pole.symm,fun x => (F.either x).symm,fun x => (F.reach x).symm,
    fun x y => by rw [add_comm];exact F.sides x y,
    fun x y => by rw [add_comm];exact F.tests x y⟩

def Kept (u : Point D) := F.right.rad u = 0

theorem zero (h : F.Kept u) : δ p u (F.left.up (F.left.pr u)) = 0 :=
  le_antisymm ((F.reach u).1.trans_eq h) (F.ok.travel.nn _ _)

theorem radius (h : F.right.pr u = pt F.right.pole) : F.Kept u := by
  rw [Kept,Half.rad,h]
  exact F.right.ok.travel.refl _

theorem disj (u : Point D) : F.Kept u ∨ F.rev.Kept u :=
  (F.either u).symm.imp F.radius F.rev.radius

theorem forget (h : ¬ F.Kept u) : F.left.pr u = pt F.left.pole :=
  (F.either u).resolve_right (mt F.radius h)

theorem kept_coord (h : F.Kept u) : coord p (F.left.pr u) = coord p u := by
  rw [←F.left.coords]
  exact congrArg Plane.pt (dist_eq_zero.mp
    (le_antisymm ((F.ok _ _).chord.trans_eq (F.zero h)) dist_nonneg)).symm

theorem kept_label (h : F.Kept (pt i)) : p (F.left.lab i).val = p i.val := by
  have c := F.kept_coord h
  rwa [F.left.mark,at_mark,at_mark] at c

end Forked

end Germ

end
end Oct.Lattice
