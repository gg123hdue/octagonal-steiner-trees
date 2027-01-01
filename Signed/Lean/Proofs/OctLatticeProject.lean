import OctLatticeEmbedding
import OctLatticeTrace
import OctLatticeDeveloped

/-!
Projected rays through the actual occurrences of vertices and panels.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
namespace Developed

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane} (U : Developed D p)

def source (i : V) := (aligned U.chart.reversed p i).pt
def target (i : V) := Wind.mark (U.listing.index i)
def site (i : ℕ) := U.target (U.listing.key i)
def tangentAt (i : ℕ) := tangent (U.listing.index (U.listing.key i))
def panelAt (i j k : ℕ) : Finset V :=
  {U.listing.key i,U.listing.key j,U.listing.key k}

abbrev Lens := Wind.Gauge D U.source U.target

theorem lens (d : Polygon D) : Nonempty U.Lens := gauge U.listing d U.reg U.ccw

def axis (i j : ℕ) (a : Finset V) : Ray V := ⟨a,U.rim.displacement i j⟩

structure Holds (i j : ℕ) (a : Finset V) : Prop where
  face : a ∈ D
  atLeft : U.listing.key i ∈ a
  atRight : U.listing.key j ∈ a
  diff : U.listing.key i ≠ U.listing.key j

theorem raw (i j : ℕ) :
    U.rim.displacement i j = U.source (U.listing.key j) - U.source (U.listing.key i) :=
  U.chart.difference _ _

theorem neighbour_face {i j k : ℕ} (h : Bridge.successive (U.rim.star i) j k) :
    U.Holds i j (U.panelAt i j k) ∧ U.Holds i k (U.panelAt i j k) ∧
    0 < det (U.rim.displacement i j) (U.rim.displacement i k) := by
  have g := U.fans.face h
  exact ⟨⟨g.1,by simp [panelAt],by simp [panelAt],(U.reg.side g).1⟩,
    ⟨g.1,by simp [panelAt],by simp [panelAt],(U.reg.side g.rotate.rotate).1.symm⟩,
    by rw [U.raw,U.raw];exact g.2⟩

variable {U} (G : U.Lens) {i j k : ℕ} {a b : Finset V}

theorem Holds.proj (h : U.Holds i j a) : G.out (U.axis i j a) = U.site j-U.site i := by
  change G.lift a (U.rim.displacement i j) = _
  rw [U.raw]
  exact G.fit a h.face _ h.atLeft _ h.atRight

theorem Holds.high (h : U.Holds i j a) : 0 < det (U.tangentAt i) (G.out (U.axis i j a)) := by
  rw [h.proj G]
  change Wind.high (U.listing.index (U.listing.key i))
    (mark (U.listing.index (U.listing.key j)))
  apply above
  intro e
  exact h.diff (by
    rw [← U.listing.atVertex _ (U.listing.mem i),e,U.listing.atVertex _ (U.listing.mem j)])

theorem Holds.same (h : U.Holds i j a) (g : U.Holds i j b) :
    G.Angle (U.axis i j a) (U.axis i j b) 0 := by
  refine Gauge.Angle.same (x:=U.axis i j a) (y:=U.axis i j b) G ?_ rfl
  change Wind.Step D U.source a (U.rim.displacement i j) b (U.rim.displacement i j)
  rw [U.raw]
  exact .edge h.face g.face h.atLeft h.atRight g.atLeft g.atRight h.diff

theorem Holds.rev (h : U.Holds i j a) : U.Holds j i a :=
  ⟨h.face,h.atRight,h.atLeft,h.diff.symm⟩

theorem axis_rev (i j : ℕ) (a : Finset V) :
    (U.axis i j a).rev = U.axis j i a := by
  simp [axis,Ray.rev,Rim.displacement]

theorem swept_angle {l s t : List ℕ} {u : ℝ}
    (e : U.rim.star i = s ++ (j::l) ++ t)
    (path : Swept (U.rim.displacement i) j l k u)
    (h : U.Holds i j a) (g : U.Holds i k b) :
    G.Angle (U.axis i j a) (U.axis i k b) u := by
  induction path generalizing s a with
  | nil => exact h.same G g
  | @add j m k l u v c _ ih =>
    have pos : Bridge.successive (U.rim.star i) j m :=
      ⟨s,l++t,by rw [e];simp⟩
    obtain ⟨x,y,d⟩ := U.neighbour_face pos
    have tail := ih (s:=s++[j]) (by rw [e];simp) y g
    have cell : G.Angle (U.axis i j (U.panelAt i j m)) (U.axis i m (U.panelAt i j m)) u :=
      G.corner (x:=U.axis i j (U.panelAt i j m)) (y:=U.axis i m (U.panelAt i j m))
        (.face (nonzero d).1 (nonzero d).2) c
    have first := (h.same G x).add cell (h.high G) (x.high G) (y.high G)
    rw [zero_add] at first
    exact first.add tail (h.high G) (y.high G) (g.high G)

theorem between_high {u x y z : Vec} (a : 0 < det u x) (b : 0 < det u z)
    (c : 0 < det x z) (d : 0 < det x y) (e : 0 < det y z) : 0 < det u y := by
  have h : det u y * det x z = det u x * det y z + det u z * det x y := by
    unfold det; ring
  exact pos_of_mul_pos_left (h.symm ▸ add_pos (mul_pos a e) (mul_pos b d)) c.le

theorem corner_pos {x y : Vec} {u : ℝ} (h : Corner x y u) : 0 < det x y := by
  obtain ⟨hu,hh,i,a,b⟩ := h
  exact bearing_pos a b (by linarith) (by linarith)

def ArmAt (U : Developed D p) (i j k : ℕ) (x : Vec) : Ray V := ⟨U.panelAt i j k,x⟩

theorem project_occupied {s t : List ℕ} {m n : ℕ} {x : Vec} {A B : ℝ}
    (e : U.rim.star i = s ++ j::k::t)
    (occ : Occupied (U.rim.displacement i) m n j k s t x A B) :
    (∀ {a : Finset V}, U.Holds i m a → G.Angle (U.axis i m a) (U.ArmAt i j k x) A) ∧
    (∀ {b : Finset V}, U.Holds i n b → G.Angle (U.ArmAt i j k x) (U.axis i n b) B) := by
  obtain ⟨l,_,u,v,w,z,el,_,left,hc,hd,right,rfl,rfl⟩ := occ
  obtain ⟨h,g,d⟩ := U.neighbour_face (i:=i) (j:=j) (k:=k) ⟨s,t,e⟩
  have first : G.Angle (U.axis i j (U.panelAt i j k)) (U.ArmAt i j k x) v :=
    G.corner (x:=U.axis i j (U.panelAt i j k)) (y:=U.ArmAt i j k x)
      (.face (nonzero (corner_pos hc)).1 (nonzero (corner_pos hc)).2) hc
  have last : G.Angle (U.ArmAt i j k x) (U.axis i k (U.panelAt i j k)) w :=
    G.corner (x:=U.ArmAt i j k x) (y:=U.axis i k (U.panelAt i j k))
      (.face (nonzero (corner_pos hd)).1 (nonzero (corner_pos hd)).2) hd
  have xy := ((G.chart (U.panelAt i j k)).pos _ _).mpr (corner_pos hc)
  have yz := ((G.chart (U.panelAt i j k)).pos _ _).mpr (corner_pos hd)
  have xz := ((G.chart (U.panelAt i j k)).pos _ _).mpr d
  have hi : 0 < det (U.tangentAt i) (G.out (U.ArmAt i j k x)) :=
    between_high (h.high G) (g.high G) xz xy yz
  constructor
  · intro a ha
    have e' : U.rim.star i = [] ++ (m::l) ++ k::t := by rw [← el,e];simp
    exact (swept_angle G e' left ha h).add first (ha.high G) (h.high G) hi
  · intro b hb
    have e' : U.rim.star i = (s++[j]) ++ (k::t) ++ [] := by rw [e];simp
    exact last.add (swept_angle G e' right g hb) hi (g.high G) (hb.high G)

end Developed

end
end Oct.Lattice
