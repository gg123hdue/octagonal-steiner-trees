import OctLatticeLandmark
import BridgeBranch

/-!
The orientation at a junction persists under the comparison map, including a junction on a seam.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted

namespace Developed.Drawing
variable {V M J : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {U : Developed D p} {T : Topology M J} {lift : Node M J → Point D}
    {g : U.Lens} (W : Drawing g T lift)
    {a b c : Option M} {j : J} {N K : List (Node M J)}

variable (P : U.Route (lift (joint j)) (lift (leaf a)))
    (Q : U.Route (lift (joint j)) (lift (leaf b)))
    (R : U.Route (lift (joint j)) (lift (leaf c)))

theorem transverse_corner {x y : Vec} (h : 0 < det x y) : OpenTurn (-x) y := by
  exact transverse (by rw [show det (-x) y = -det x y by simp [det]; ring]
                       exact neg_ne_zero.mpr h.ne')

include W in
theorem central (h : 0 < det P.first.v Q.first.v) :
    Wind.Step D U.source P.first.face (-P.first.v) Q.first.face Q.first.v :=
  P.x.reverse.step Q.x (W.tip_free j) (transverse_corner h)

theorem branches_clear (u : P.Covered (W.land N)) (v : Q.Covered (W.land K))
    (h : ∀ w ∈ N, w ∈ K → w = joint j) (angle : 0 < det P.first.v Q.first.v) :
    Clear (W.branch P) (W.branch Q) := by
  have common := W.land_meet P Q u v h
  constructor
  · have e := g.openStep (W.central P Q angle) (transverse_corner angle)
    rw [g.neg] at e
    exact Gauge.scaled_turn e (P.x.along g).neg (Q.x.along g)
  · apply clear
    intro z hz gz
    have eq := common _ (P.tail_sub hz) gz
    exact P.initial (eq ▸ hz)
  · apply clear
    intro z hz gz
    have h : points P.all z := by
      apply points_cons.mpr
      exact .inl ((points_cons.mp hz).resolve_right (by simp [points]))
    have eq := common _ h (Q.tail_sub gz)
    exact Q.initial (eq ▸ gz)

theorem branches_orient (u : 0 < det P.first.v Q.first.v)
    (v : 0 < det Q.first.v R.first.v) (w : 0 < det R.first.v P.first.v) :
    orient (W.branch P).ray (W.branch Q).ray (W.branch R).ray = -1 := by
  have e := g.center (W.central P Q u) (W.central Q R v) (W.central R P w)
  have hp : Wind.Along (W.branch P).ray (g.lift P.first.face P.first.v) := P.x.along g
  have hq : Wind.Along (W.branch Q).ray (g.lift Q.first.face Q.first.v) := Q.x.along g
  have hr : Wind.Along (W.branch R).ray (g.lift R.first.face R.first.v) := R.x.along g
  rw [orient,hp.neg.left,hq.right,hq.neg.left,hr.right,hr.neg.left,hp.right]
  exact e.trans (orient_pos u v w)

end Developed.Drawing

end
end Oct.Lattice
