import OctLatticePorts
import BridgePairs

/-!
The unrestricted boundary certificate from actual traced tree edges, without an angular cap.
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
    {a b : Option M} {j : J} {P : Pose T} {O : Vec}
    [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]

omit [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J] in
theorem site_at {i : ℕ} (eq : W.home a = U.rim.key i) :
    U.output (lift (leaf a)) = U.site i := by
  rw [W.labels,U.output_mark,eq]
  rfl

theorem paired {i k n : ℕ} (h : Heads T j)
    (align : ∀ i, U.dev (lift i) = P.physical O i) (ref : P.ref = U.chart.reversed)
    (eq : W.home a = U.rim.key i) (eq' : W.home b = U.rim.key k)
    (path : Joined T (Corners T (P.physical O)) a b n) :
    U.Drawn (P.system h O W.home) (W.tipFace h) g i k n := by
  obtain ⟨e,f,l,r,nd⟩ := path
  obtain ⟨R,first,last,cov,proof⟩ := W.road r nd
  have trace := proof (by rw [funext align])
  have start := W.visibility R cov (fun _ => R.tail_sub) R.initial
  have stop := W.visibility R cov (fun _ => R.lead_sub) R.final
  obtain ⟨_,aa⟩ := r.start
  obtain ⟨_,bb⟩ := r.finish
  have x := first.trans (W.exit_at h align ref eq aa)
  have y := last.trans (congrArg Ray.rev (W.exit_at h align ref eq' bb.rev))
  unfold Route.Turns at trace
  rw [W.site_at eq,W.site_at eq',x,y] at trace
  rw [W.site_at eq] at start
  rw [W.site_at eq'] at stop
  exact ⟨_,_,_,trace,start,stop⟩

theorem successive {i : ℕ} {l : List (Option M)} {ns : List ℕ} (h : Heads T j)
    (align : ∀ i, U.dev (lift i) = P.physical O i) (ref : P.ref = U.chart.reversed)
    (listed : l.map W.home = Bridge.run U.rim.key i l.length)
    (paths : Pairs T (Corners T (P.physical O)) l ns) :
    U.Arcs (P.system h O W.home) (W.tipFace h) g i ns := by
  induction paths generalizing i with
  | one => exact .nil _
  | @cons a b xs n ns path _ ih =>
    rw [List.map_cons,List.length_cons,Bridge.run_next] at listed
    obtain ⟨u,v⟩ := List.cons.inj listed
    have q := ih v
    rw [List.map_cons,List.length_cons,Bridge.run_next] at v
    exact .cons (W.paired h align ref u (List.cons.inj v).1 path) q

theorem traces {u v : Limb M J} (h : Heads T j)
    (align : ∀ i, U.dev (lift i) = P.physical O i) (ref : P.ref = U.chart.reversed)
    (ordered : Bridge.Rooted.Ordered U W.home u v)
    (pair : Glued T P.ink u v) :
    U.Arcs (P.system h O W.home) (W.tipFace h) g 1
      (ledger (P.draw (Bridge.Rooted.names U W.home) u)
        (P.draw (Bridge.Rooted.names U W.home) v)) := by
  have e := congrArg List.length ordered
  rw [List.length_map,Bridge.run_length] at e
  apply W.successive h align ref _ (pair.pairs P O _)
  rw [e];exact ordered

theorem boundary {u v : Limb M J} {β : ℝ} (unit : UnitMesh D p)
    (h : Heads T j) (align : ∀ i, U.dev (lift i) = P.physical O i)
    (seated : Registered P U W.home O) (pair : Glued T P.ink u v) (anchor : u.root = P.pivot)
    (head : ∃ l, u.marks++v.marks = a::l) (first : U.rim.key 1 = W.home a)
    (local_min : Pressure.Local (arms T) (address W.home) (P.world O) (labelDist D p) β)
    (hp : 0 < β) (hb : β ≤ (7+r)/10) (cost : (∑ e, P.len e) = Pressure.aim (Label D) β) :
    ∃ t, Bridge.Parameters r U.chart.s t U.chart.run ∧
      Bridge.Boundary r t U.chart.run (P.draw (Bridge.Rooted.names U W.home) u)
        (P.draw (Bridge.Rooted.names U W.home) v) := by
  have order := W.order align pair head first
  exact U.boundary_traced (P.system h O W.home) (W.tipFace h) g W.polygon unit
    seated.mark (W.tip_entry h align seated.mirror) local_min (address_injective _) hp hb
    ((P.original_cost O).trans cost) (order.sites P) (order.rays seated pair anchor h)
    (W.traces h align seated.mirror order pair)

end Developed.Drawing

end
end Oct.Lattice
