import BridgeMoves
import BridgeReverse
/-! The actual choice of orientation, chart, start label, cherry, total and pressure fields from a regular extremal tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)

variable {M J W : Type} [DecidableEq W] [Fintype W] {T : Topology M J}
variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]
variable {A : Motion.Mesh W} {p : W → V} {home : Option M ≃ Label A.faces}
variable {lift : Node M J → A.Pt} {a b : Limb M J} {P : Pose T}
variable {U : Developed A.faces (dev p)} {O : V} {t : ℝ} {len : M ⊕ J → ℝ}

/-- No order in the finite checker, chart, pressure, labels-on-a-grid
condition or contraction hypothesis is part of the source data. -/
structure Source (T : Topology M J) (A : Motion.Mesh W) (p : W → V)
    (home : Option M ≃ Label A.faces) (lift : Node M J → A.Pt)
    (O : V) (t : ℝ) (len : M ⊕ J → ℝ) : Prop where
  mode : t=0 ∨ t=1
  many : 3 ≤ Fintype.card M
  positive : ∀ e, 0 < len e
  regular : Regular T A p home lift (fun x => O + T.nodePoint t len x)
  unit : UnitMesh A.faces (dev p)
  minimal : (∑ e, len e) ≤ cost A.faces Finset.univ p
  smaller : ¬Violation A.faces (dev p) id alpha (Fintype.card M)
  optimum : Optimum A p

structure Installed (P : Pose T) (A : Motion.Mesh W) (p : W → V)
    (home : Option M ≃ Label A.faces) (lift : Node M J → A.Pt)
    (O : V) (U : Developed A.faces (dev p)) (a b : Limb M J) : Prop where
  regular : Regular T A p home lift (P.world O)
  many : 3 ≤ Fintype.card M
  unit : UnitMesh A.faces (dev p)
  minimal : (∑ e, P.len e) ≤ cost A.faces Finset.univ p
  smaller : ¬Violation A.faces (dev p) id alpha (Fintype.card M)
  optimum : Optimum A p
  pair : Glued T P.ink a b
  anchor : a.root=P.pivot
  cherry : a.marks.length=2
  mirror : P.ref=U.chart.reversed
  offset : P.translate=reflect P.ref (O-placed A.faces (dev p) U.anchor)
  first : ∃ i l, a.marks++b.marks=i::l ∧ U.rim.key 1=home i

omit [DecidableEq M] [DecidableEq J] [Fintype W] in
theorem Source.install (h : Source T A p home lift O t len) :
    ∃ F : V → V, Move F ∧ ∃ (P : Pose T) (U : Developed A.faces (dev (F ∘ p)))
      (a b : Limb M J), P.t=t ∧ P.len=len ∧ Installed P A (F ∘ p) home lift (F O) U a b := by
  obtain ⟨l,v,pair,num,_⟩ := at_cherry T (palette t false) h.many
  let F := rectify T l.root t false
  have move : Move F := rectify_move _ _ _ _
  have unit := Rotate.unit move h.unit
  have regular := Rotate.regular move h.regular
  obtain ⟨i,⟨c⟩⟩ := polygon_chart A.polygon unit.unit
  obtain ⟨a,b,joined,pivot,mark⟩ := pair.orient c.reversed
  obtain ⟨q,tail,head⟩ : ∃ q tail, a.marks++b.marks=q::tail := by
    cases eq : a.marks++b.marks with
    | nil =>
      have k := congrArg List.length eq
      rw [List.length_append,List.length_nil] at k
      omega
    | cons => exact ⟨_,_,rfl⟩
  have reg := Oct.Lattice.regular unit regular.pos c.reversed
  obtain ⟨L,hL,ho⟩ := orient_from A.polygon reg (home q)
  obtain ⟨S⟩ := fans_exist A.polygon reg ho
  let U : Developed A.faces (dev (F ∘ p)) := ⟨i,c,L,reg,ho,S⟩
  let P : Pose T := ⟨l.root,t,h.mode,c.reversed,
    reflect c.reversed (F O-placed A.faces (dev (F ∘ p)) i),len,h.positive⟩
  have world : F ∘ (fun x => O + T.nodePoint t len x) = P.world (F O) :=
    funext fun x => move.add_eq O _
  rw [world] at regular
  refine ⟨F,move,P,U,a,b,rfl,rfl,regular,h.many,unit,?_,
    Rotate.prior move A.polygon h.smaller,Rotate.optimum move h.optimum,joined,pivot,
    mark.trans num,rfl,rfl,q,tail,head,hL⟩
  rw [Rotate.length move A.polygon]
  exact h.minimal

omit [DecidableEq M] [DecidableEq J] in
theorem Installed.winner (h : Installed P A p home lift O U a b)
    (order : TripodOrder T P.ink (serial U home)) : Winner P U home a b lift O := by
  exact ⟨A.polygon,h.unit,h.regular.pos,h.many,h.pair,h.anchor,h.cherry,h.mirror,h.offset,
    h.regular.placed,h.regular.labels,h.regular.edge_bound,h.minimal,h.smaller,
    h.regular.pressure h.many h.unit h.minimal h.optimum,order,h.first⟩

end Oct.Bridge.Rooted
