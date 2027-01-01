import OctLatticeGround
import BridgeAtlas

/-!
From local pressure and a geometric unit polygon to the grounded checker data.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked

namespace Developed
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} (U : Developed D p)
    {J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : Label D → X} {A : Pressure.Arms X H} {x : X → ℝ × ℝ}
    (P : Pressure.Pure A m x J) {b : ℝ}

/-- Once the local metric variation and actual entry segments are given,
no pressures, contact list, angular counts, or order around the starts
are supplied as inputs. -/
theorem realize [Fintype X] (d : Polygon D) (unit : UnitMesh D p)
    (hr : 4 ≤ U.chart.run) (mark : ∀ i, placed D p i = x (m i))
    (entry : ∀ i, Starts D p i (leafVector P i))
    (local_min : Pressure.Local A m x (labelDist D p) b)
    (hm : Function.Injective m) (hpos : 0 < b) (hb : b ≤ (7+r)/10)
    (cost : A.cost x = Pressure.aim (Label D) b) :
    ∃ (t : ℝ) (G : Bridge.Geometry r t U.chart.run),
      Bridge.Parameters r U.chart.s t U.chart.run ∧ U.rim.Grounded P G := by
  obtain ⟨enter⟩ := U.entrance P entry
  obtain ⟨t,_,G,pars,_,size,star,middle,lab,_,heads,front⟩ :=
    U.rim.from_local P hr mark enter (U.complete d unit) local_min
      (fun _ _ hn => (unit.intrinsic d hn).1) hm (d.label_symm p) hpos hb cost
  exact ⟨t,G,pars,U.rim.ground P hr enter G size star middle lab heads front⟩

def names (i : ℕ) := U.chart.label (U.rim.key i)

theorem neighbour (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ U.rim.m) :
    Bridge.Adjacent (U.names i) (U.names (Bridge.nextAt U.rim.m i)) :=
  U.chart.adj (U.rim.edge i _ (by rw [U.rim.shape i lo hi]; simp))

theorem endpoint {X Y : Bridge.Tree ℝ} (hr : U.chart.run < 4)
    (sites : X.labels++Y.labels = Bridge.run U.names 1 U.rim.m) :
    Bridge.Boundary r (q^2) U.chart.run X Y := by
  apply Bridge.Boundary.endpoint hr
  · rw [sites]
    apply Bridge.consecutive_run
    intro j lo hi
    have hh := U.neighbour j lo (by omega)
    rwa [Bridge.nextAt,ite_eq_right (by omega)] at hh
  · have he := congrArg List.length sites
    rw [List.length_append,Bridge.run_length] at he
    change X.count+Y.count=U.rim.m at he
    rw [←he] at sites
    obtain ⟨a,b⟩ := Bridge.split_run sites (show X.labels.length=X.count by rfl)
    have left := (Bridge.Tree.travel a true).1
    have right := (Bridge.Tree.travel b false).2.1
    rw [show 1+X.count+Y.count-1=U.rim.m by omega] at right
    rw [left,right]
    have many : 3 ≤ U.rim.m := U.listing.many
    have hh := U.neighbour U.rim.m (by omega) le_rfl
    rwa [Bridge.nextAt,ite_eq_left rfl] at hh

theorem endpoint_params (U : Developed D p) :
    Bridge.Parameters r U.chart.s (q^2) U.chart.run :=
  U.chart.params ⟨le_rfl,by linarith [q_sq,one_add_q,r_lo]⟩

end Developed

end
end Oct.Lattice
