import OctLatticeLocated
import OctLatticeTurns

/-!
The lift-to-boundary theorem for arbitrary numbers of marks, using actual angle traces.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count

namespace Developed
variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane} (U : Developed D p)
    {J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : Label D → X} {A : Pressure.Arms X H} {z : X → ℝ × ℝ}
    (P : Pressure.Pure A m z J) (f : Label D → Face D)
    (g : U.Lens) {b t : ℝ} {G : Bridge.Geometry r t U.chart.run}

/-- A polygonal comparison path with its physical right bends.
The first ray leaves the first mark and the last meets the second. -/
def Drawn (i j n : ℕ) :=
  ∃ pt E F, g.Trace (U.site i) (U.site j) pt (U.arrow P f i) (U.arrow P f j).rev n E F ∧
    Visible (U.site i) E ∧ Visible (U.site j) F

inductive Arcs : ℕ → List ℕ → Prop
  | nil (i : ℕ) : Arcs i []
  | cons {i n : ℕ} {l : List ℕ} : U.Drawn P f g i (i+1) n →
      Arcs (i+1) l → Arcs i (n::l)

theorem holder (i : ℕ) (hi : ValidKey (count D) i) :
    ∃ a, U.Holds i (Bridge.nextAt U.rim.m i) a := by
  obtain ⟨k,h⟩ := (U.ccw i hi).1
  exact ⟨_,h.1,by simp,by simp;exact Or.inr (Or.inl rfl),(U.reg.side h).1⟩

theorem angle {i n : ℕ} (h : U.Located P f g G) (lo : 1 ≤ i) (hi : i < G.M.m)
    (d : U.Drawn P f g i (i+1) n) :
    n = G.angle i := by
  have size := h.real.size
  have hi' : ValidKey (count D) i :=
    ⟨lo,hi.le.trans_eq (show G.M.m = count D from size)⟩
  obtain ⟨a,ha⟩ := U.holder i hi'
  have e : Bridge.nextAt G.M.m i = i+1 := by rw [Bridge.nextAt,ite_eq_right hi.ne]
  have r : Bridge.prevAt G.M.m (i+1) = i := by
    unfold Bridge.prevAt
    split <;> omega
  rw [← size,e] at ha
  have s := h.sectors i lo hi.le
  have t := h.sectors (i+1) (by omega) hi
  dsimp only at s t
  rw [e] at s
  rw [r] at t
  have edge : i+1 ∈ G.M.star i := by rw [G.shape i lo hi.le,e];simp
  obtain ⟨pt,E,F,path,a1,a2⟩ := d
  have z := t.2 ha.rev
  have eq := path.angles (z:=U.axis i (i+1) a) a1 a2 (ha.proj g) (s.1 ha)
    (by rw [axis_rev,show (U.arrow P f (i+1)).rev.rev = U.arrow P f (i+1) from
        (by simp [Ray.rev])]; exact z)
  rw [U.rim.part_opposite G edge] at eq
  apply Nat.cast_injective (R:=ℝ)
  rw [Bridge.Geometry.angle,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  linarith

theorem read_arcs {i : ℕ} {l : List ℕ}
    (h : U.Located P f g G) (paths : U.Arcs P f g i l)
    (lo : 1 ≤ i) (hi : i+l.length ≤ G.M.m) : l = Bridge.run G.angle i l.length := by
  induction paths with
  | nil => rfl
  | @cons i n l p _ ih =>
    rw [List.length_cons] at hi
    rw [List.length_cons,Bridge.run_next,← U.angle P f g h lo (by omega) p,
      ← ih (by omega) (by omega)]

theorem read_paths {x y : Bridge.Tree ℝ}
    (h : U.Located P f g G)
    (sites : x.labels++y.labels = Bridge.run U.names 1 U.rim.m)
    (rays : x.heads true++y.heads false = Bridge.run (U.rim.bearingAt P) 1 U.rim.m)
    (paths : U.Arcs P f g 1 (ledger x y)) : Bridge.Read G x y := by
  have eq := congrArg List.length sites
  rw [List.length_append,Bridge.run_length] at eq
  change x.count+y.count=U.rim.m at eq
  have size := h.real.size.trans eq.symm
  have len : (ledger x y).length = x.count+y.count-1 := by
    rw [ledger,List.length_append,List.length_cons,x.turns_length,y.turns_length]
    have := x.count_pos
    have := y.count_pos
    omega
  have length : 1 + (ledger x y).length ≤ G.M.m := by have := x.count_pos; omega
  have read := U.read_arcs P f g h paths le_rfl length
  rw [len] at read
  refine ⟨size,?_,?_,read⟩
  · rw [eq,funext h.real.labels]; exact sites
  · rw [eq,funext h.real.heads]; exact rays

theorem boundary_traced [Fintype X] {x y : Bridge.Tree ℝ} (d : Polygon D)
    (unit : UnitMesh D p) (mark : ∀ i, placed D p i = z (m i))
    (entry : ∀ i, StartsIn p i (leafVector P i) (f i))
    (local_min : Pressure.Local A m z (labelDist D p) b)
    (hm : Function.Injective m) (hpos : 0 < b) (hb : b ≤ (7+r)/10)
    (cost : A.cost z = Pressure.aim (Label D) b)
    (sites : x.labels++y.labels = Bridge.run U.names 1 U.rim.m)
    (rays : x.heads true++y.heads false = Bridge.run (U.rim.bearingAt P) 1 U.rim.m)
    (paths : U.Arcs P f g 1 (ledger x y)) :
    ∃ t : ℝ, Bridge.Parameters r U.chart.s t U.chart.run ∧
      Bridge.Boundary r t U.chart.run x y := by
  by_cases hr : U.chart.run < 4
  · exact ⟨_,U.endpoint_params,U.endpoint hr sites⟩
  obtain ⟨t,G,par,h⟩ := U.locate P f g d unit (by omega) mark entry local_min hm hpos hb cost
  exact ⟨t,par,.generic G (U.read_paths P f g h sites rays paths)⟩

end Developed

end
end Oct.Lattice
