import OctLatticeGermTransit
import MarkedFuseEarn

/-!
The transfer maps for deleting redundant faces and contracting an edge
of zero length. They preserve both marked distances and every pointwise
strictly convex distance. No positivity or uniqueness of lifts is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Lattice.Germ
open Finset Oct.Marked
open Oct.Motion (XY)
open Oct.Extremal (dev)
variable {V : Type} [DecidableEq V] {D B L R : Complex V} {p : V → XY} {i j v : V}

theorem transit_cover (h : Covers B D) (k : Covers D B) (g : solid B p) :
    Nonempty (Transit D p B p) := by
  have s := k.solid h g
  let e := Finset.Subset.antisymm h.vert k.vert
  refine ⟨⟨s,g,rename e,h.up,fun _ => rfl,?_,?_,?_,?_,?_⟩⟩
  · intro x
    exact congrArg Plane.pt (same_development (x:=h.up x) (y:=x) (dev p) rfl)
  · intro x y
    exact le_antisymm (h.short ((s x y).changeDev (roundDev _ p))).2
      (k.short ((g (h.up x) (h.up y)).changeDev (roundDev _ p))).2
  · intro x y
    exact le_antisymm (h.short (f:=id) (s (pt x) (pt y))).2
      (k.short (f:=id) (g (h.up (pt x)) (h.up (pt y)))).2
  · exact fun x => ⟨rename e.symm x,rfl⟩
  intro x
  exact ⟨k.up x,congrArg Plane.pt (same_development (x:=k.up x) (y:=x) (dev p) rfl),
    g.test.refl _⟩

theorem transit_weld (h : Weld D (dev p) i j v L R) (g : solid (relabel D (fuse i j)) p) :
    Nonempty (Transit D p (relabel D (fuse i j)) p) := by
  let f := fusePoint D h.ne.1
  have place (x : Point D) : coord p (f x) = coord p x :=
    congrArg Plane.pt (fuse_dev h.ne.1 h.zero _)
  refine ⟨⟨h.disk.solid _,g,fuseLabel D i j,f,fuse_mark h.ne.1,place,?_,?_,
    fuse_onto D i j,?_⟩⟩
  · intro x y
    refine le_antisymm (h.test_contract x y) ?_
    apply ((g (f x) (f y)).changeDev (roundDev _ p)).lower
    intro b c path
    obtain ⟨_,t⟩ := h.lift_route (a:=x) (b:=y) (f:=Rounded.ofPlane 0) path rfl rfl
    exact t.bound
  · intro x y
    refine le_antisymm ?_ ?_
    · unfold cost labelDist
      rw [←fuse_mark h.ne.1,←fuse_mark h.ne.1]
      exact fuse_forward h.ne.1 h.zero _ _ (h.disk.joined _ _ _)
    apply (g (pt (fuseLabel D i j x)) (pt (fuseLabel D i j y))).lower
    intro b c path
    obtain ⟨_,t⟩ := h.lift_route (f:=id) path (fuse_mark h.ne.1 x) (fuse_mark h.ne.1 y)
    exact t.bound
  intro x
  obtain ⟨a,ha,hx⟩ := x.property
  obtain ⟨s,hs,e⟩ := mem_image.mp ha
  rw [←e] at hx
  obtain ⟨q,hq,eq⟩ := fuse_preimage h.ne.1 hx
  let y : Point D := ⟨q,s,hs,hq⟩
  have E : f y = x := Subtype.ext eq
  exact ⟨y,(place y).symm.trans (congrArg (coord p) E),E.symm ▸ g.test.refl _⟩

end Oct.Lattice.Germ
