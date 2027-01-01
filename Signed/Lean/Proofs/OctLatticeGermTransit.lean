import OctLatticeGermData

/-!
Exact transfers through a change of triangulation, including weak polygons.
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

/-- A change of cell structure which can be undone in the metric quotient. -/
structure Transit (D : Complex V) (p : V → XY) (E : Complex W) (q : W → XY) where
  src : solid D p
  dst : solid E q
  lab : Label D → Label E
  send : Point D → Point E
  mark : ∀ i, send (pt i) = pt (lab i)
  place : ∀ u, coord q (send u) = coord p u
  metric : ∀ u v, gauge E q (send u) (send v) = gauge D p u v
  edge : ∀ i j, cost q (lab i) (lab j) = cost p i j
  names : Function.Surjective lab
  points : ∀ v, ∃ u, coord p u = coord q v ∧ gauge E q v (send u) = 0

/-- Explicit hypotheses for induction through changes of triangulation
and decomposition along collapsed seams. -/
structure Stable (p : V → XY) (P : Complex V → Prop) : Prop where
  segment : ∀ e : Finset V, e.card = 2 → P {e}
  positive : ∀ D, Polygon D → Positive D (dev p) → P D
  change : ∀ {D E}, Transit D p E p → P E → P D
  seam : ∀ {L R z}, Seam L R (dev p) z → solid L p → solid R p → P L → P R → P (L ∪ R)

end Germ

end
end Oct.Lattice
