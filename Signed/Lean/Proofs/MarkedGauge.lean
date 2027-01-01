import MarkedCarried

/-!
The two projections at a zero seam are jointly nonexpanding for the
strictly convex test metric. This test guards against bending a flat
octagonal direction after contracting an auxiliary component.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Extremal (dev)
open Oct.Motion Oct.Smooth
open Finset
variable {V : Type} [DecidableEq V] {D L R : Complex V} {p : V → XY} {z : V}

abbrev roundDev (D : Complex V) (p : V → XY) :=
  Rounded.ofPlane 0 ∘ develop D (dev p)

theorem Solid.test (g : Solid D (dev p)) : Travel (gauge D p) :=
  ⟨intrinsic_self _ _,fun x y => ((g x y).changeDev _).comm,
    fun x y => ((g x y).changeDev _).nonneg,
    fun x y z => ((g x y).changeDev _).triangle ((g y z).changeDev _)⟩

theorem Solid.test_direct (_g : Solid D (dev p)) {x y : Point D} {a : Finset V}
    (ha : a ∈ D) (hx : x.val ∈ simplex a) (hy : y.val ∈ simplex a) :
    gauge D p x y = dist (roundDev D p x) (roundDev D p y) :=
  intrinsic_same_face (face:=panel D) (x:=x) (y:=y) ⟨a,ha⟩ hx hy

theorem Solid.test_zero (g : Solid D (dev p)) {u v : Point D}
    (h : pathDist D (dev p) u v = 0) : gauge D p u v = 0 := by
  have b := (g u v).rescale (roundDev D p) (kappa_pos 0)
    (fun i j => G_le 0 ((develop D (dev p) i).pt - (develop D (dev p) j).pt))
  change gauge D p u v ≤ kappa 0 * pathDist D (dev p) u v at b
  rw [h,mul_zero] at b
  exact le_antisymm b (g.test.nn _ _)

namespace Seam
theorem gauge_step (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    (a : Finset V) (ha : a ∈ L ∪ R) (x y : Point (L ∪ R))
    (hx : x.val ∈ simplex a) (hy : y.val ∈ simplex a) :
    gauge L p (h.leftPoint x) (h.leftPoint y) +
    gauge R p (h.rightPoint x) (h.rightPoint y) ≤
      dist (roundDev (L ∪ R) p x) (roundDev (L ∪ R) p y) := by
  rcases mem_union.mp ha with l|r
  · have xl : x.val ∈ realization L := ⟨a,l,hx⟩
    have yl : y.val ∈ realization L := ⟨a,l,hy⟩
    simp only [leftPoint,rightPoint,dite_eq_left xl,dite_eq_left yl,k.test.refl,add_zero]
    rw [g.test_direct l hx hy,roundDev,Function.comp_apply,Function.comp_apply,congrArg (Rounded.ofPlane 0) (same_development (x:=(⟨x.val,xl⟩ : Point L)) (y:=x) (dev p) rfl),
      congrArg (Rounded.ofPlane 0) (same_development (x:=(⟨y.val,yl⟩ : Point L)) (y:=y) (dev p) rfl)]
    exact le_rfl
  · let u : Point R := ⟨x.val,a,r,hx⟩
    let v : Point R := ⟨y.val,a,r,hy⟩
    have ex : roundDev R p u = roundDev (L ∪ R) p x := congrArg (Rounded.ofPlane 0) (same_development (x:=u) (y:=x) (dev p) rfl)
    have ey : roundDev R p v = roundDev (L ∪ R) p y := congrArg (Rounded.ofPlane 0) (same_development (x:=v) (y:=y) (dev p) rfl)
    have base : gauge R p u v =
        dist (roundDev (L ∪ R) p x) (roundDev (L ∪ R) p y) := by rw [k.test_direct r hx hy,ex,ey]
    obtain ⟨xl,xr⟩ := h.right_approx g k x u.property
    obtain ⟨yl,yr⟩ := h.right_approx g k y v.property
    have xl := g.test_zero xl
    have yl := g.test_zero yl
    have xr := k.test_zero xr
    have yr := k.test_zero yr
    have lcost := g.test.tri (h.leftPoint x) (asPoint L h.lz) (h.leftPoint y)
    rw [g.test.sym (asPoint L h.lz) (h.leftPoint y),xl,yl] at lcost
    have rcost := k.test.tri (h.rightPoint x) u (h.rightPoint y)
    have extra := k.test.tri u v (h.rightPoint y)
    change gauge R p (h.rightPoint x) u = 0 at xr
    change gauge R p (h.rightPoint y) v = 0 at yr
    rw [k.test.sym v (h.rightPoint y),yr,base] at extra
    rw [xr] at rcost
    linarith


theorem gauge_split (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    (x y : Point (L ∪ R)) :
    gauge L p (h.leftPoint x) (h.leftPoint y) + gauge R p (h.rightPoint x) (h.rightPoint y)
      ≤ gauge (L ∪ R) p x y := by
  apply (((h.solid g k) x y).changeDev (roundDev _ p)).lower
  intro l c route
  induction route with
  | nil => rw [g.test.refl,k.test.refl,add_zero]
  | @step x w y l c i hx hw _ ih =>
    linarith only [ih,h.gauge_step g k _ i.property x w hx hw,
      g.test.tri (h.leftPoint x) (h.leftPoint w) (h.leftPoint y),
      k.test.tri (h.rightPoint x) (h.rightPoint w) (h.rightPoint y)]

theorem oct_split (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    (x y : Point (L ∪ R)) :
    pathDist L (dev p) (h.leftPoint x) (h.leftPoint y) +
    pathDist R (dev p) (h.rightPoint x) (h.rightPoint y) ≤ pathDist (L ∪ R) (dev p) x y := by
  apply ((h.solid g k) x y).lower
  intro l c route
  induction route with
  | nil => rw [g.travel.refl,k.travel.refl,add_zero]
  | @step x w y l c i hx hw _ ih =>
    linarith only [ih,h.step g k _ i.property x w hx hw,
      g.travel.tri (h.leftPoint x) (h.leftPoint w) (h.leftPoint y),
      k.travel.tri (h.rightPoint x) (h.rightPoint w) (h.rightPoint y)]

end Seam
end Oct.Marked
