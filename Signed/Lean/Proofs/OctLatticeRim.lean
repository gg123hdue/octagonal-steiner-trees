import OctLatticeFans
import OctLatticeNumber
import OctLatticeLocal

/-!
All cyclic stars and all unit contacts are supplied by the positive polygon itself.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {L : Listing D} {v : Label D} {c : Chart (link D) (placed D p) v}

theorem Chart.difference (c : Chart (link D) (placed D p) v) (i j : Label D) :
    c.pos j - c.pos i =
      (aligned c.reversed p j.val).pt - (aligned c.reversed p i.val).pt := by
  rw [Chart.pos,Chart.pos,← reflect_sub,sub_sub_sub_cancel_right,reflect_sub]
  rfl

namespace Fans
variable (S : Fans L (aligned c.reversed p)) (reg : Regular D (aligned c.reversed p))

def rim (S : Fans L (aligned c.reversed p)) (reg : Regular D (aligned c.reversed p)) :
    Lattice.Rim c where
  m := count D
  key := L.name
  distinct := fun _ _ lo hi lo' hi' h => L.inj ⟨lo,hi⟩ ⟨lo',hi'⟩ (congrArg Subtype.val h)
  star := S.starAt
  middle i := (S.mid i).map L.index
  shape _ lo hi := S.labels ⟨lo,hi⟩
  edge _ _ h := (S.number h).2.2
  triangle := by
    intro i a b h
    have f := S.face h
    rw [c.difference,c.difference]
    exact ⟨reg.side f.rotate,f.2⟩
  third _ _ _ _ _ h g := S.third reg h g

theorem complete (d : Polygon D) (u : UnitMesh D p) :
    (S.rim (c:=c) reg).Complete (labelDist D p) := by
  refine ⟨L.onto, fun _ lo hi => S.nodup ⟨lo,hi⟩,?_⟩
  intro i lo hi j ne h
  exact S.covers (z:=j) ⟨lo,hi⟩ ((u.intrinsic d ne).2.mp h)

end Fans

/-- The anchor of the coordinate chart and the selected start of the
boundary walk are independent choices. -/
structure Developed (D : Complex V) (p : V → Plane) where
  anchor : Label D
  chart : Chart (link D) (placed D p) anchor
  listing : Listing D
  reg : Regular D (aligned chart.reversed p)
  ccw : listing.Forward (aligned chart.reversed p)
  fans : Fans listing (aligned chart.reversed p)

namespace Developed
variable (U : Developed D p)

def rim : Lattice.Rim U.chart := U.fans.rim U.reg

theorem complete (d : Polygon D) (u : UnitMesh D p) :
    U.rim.Complete (labelDist D p) := U.fans.complete U.reg d u

theorem start (U : Developed D p) : U.rim.key 1 = U.listing.name 1 := rfl

end Developed

theorem develop_order {W : Type} [DecidableEq W] {B : Complex W} {q : W → Plane}
    (d : Polygon B) (u : UnitMesh B q) (pos : Positive B q) (first : Label B) :
    ∃ U : Developed B q, U.rim.key 1 = first ∧ U.rim.Complete (labelDist B q) := by
  obtain ⟨a,⟨z⟩⟩ := polygon_chart d u.unit
  have reg := regular u pos z.reversed
  obtain ⟨L,hL,ho⟩ := orient_from d reg first
  obtain ⟨S⟩ := fans_exist d reg ho
  let U : Developed B q := ⟨a,z,L,reg,ho,S⟩
  exact ⟨U,hL,U.complete d u⟩

end
end Oct.Lattice
