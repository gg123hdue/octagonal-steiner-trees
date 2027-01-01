import BridgeRoute
import BridgePressure
import OctLatticeOrbit
import OctLatticeBoundary
/-! Recover marks and compass rays in the single developed pressure chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)
open Oct.Marked
open RealGeometry (unitPoint)

variable {M J W : Type} [DecidableEq W] {T : Topology M J} {P : Pose T} {j : J}
variable {D : Complex W} {p : W → Plane} {U : Developed D p}
variable {a b : Limb M J} {home : Option M ≃ Label D} {O : V}

def names (U : Developed D p) (home : Option M ≃ Label D) (i : Option M) :=
  U.chart.label (home i)

def grid (U : Developed D p) := frame U.chart.s U.chart.run

theorem lattice_position (U : Developed D p) (i : Label D) :
    unitPoint ((grid U).atIdx (U.chart.label i)) = U.chart.pos i := by
  have h := U.chart.eval i
  rw [(grid U).eval_point (by nlinarith only [r_sq])] at h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Pt.val] at a b
  rw [unitPoint,a,b]
  ext <;> simp

/-- The chosen linear orientation, common translation and actual
leaf coordinates, prior to attaching the finite checker chart. -/
structure Registered (P : Pose T) (U : Developed D p) (home : Option M ≃ Label D) (O : V) : Prop where
  mirror : P.ref=U.chart.reversed
  offset : P.translate = reflect P.ref (O-placed D p U.anchor)
  mark : ∀ i, placed D p i=P.world O (address home i)

theorem rectify_reflect (T : Topology M J) (pivot : Node M J) (t : ℝ) (b : Bool) (x : V) :
    reflect b (rectify T pivot t false x) = rectify T pivot t b x := by
  rw [rectify,rectify,reflect_smul]
  rfl

theorem Registered.located (g : Registered P U home O) : P.Located (grid U) (names U home) := by
  intro i
  rw [names,lattice_position,Chart.pos,g.mark,address,home.symm_apply_apply,Pose.world,
    Pose.point,unit_scaled,g.offset,←g.mirror,
    show ∀ z : V, O+z-placed D p U.anchor = (O-placed D p U.anchor)+z from
      fun z => by abel,reflect_add,rectify_reflect]

def Pose.bearing (P : Pose T) (i : Option M) :=
  direction (P.sign (leaf i)) (P.ink (T.colour (leafKey T i)))

theorem Pose.bearings {x : Node M J} (h : Rooted.Track T P.ink x a)
    (name : Option M → Disk.Idx) :
    (P.draw name a).heads (P.sign a.root) = a.marks.map P.bearing := by
  induction h with
  | @tip e i _ ac =>
    rw [Pose.draw,Tree.heads,Limb.marks,List.map_singleton,Pose.bearing,ac.key]
    rfl
  | @fork e j l v _ _ _ hl hv il iv =>
    rw [Pose.draw,Tree.heads,Limb.marks,List.map_append,Limb.root,←il,←iv,
      P.sign_opposite hl.link.rev,P.sign_opposite hv.link.rev]

theorem palette_base (t : ℝ) (b : Bool) (i : Colour) :
    palette t b i = swapIndex b (palette t false i) := by
  have eq (a : Colour) : flip a = flipColour a := by fin_cases a <;> rfl
  cases b <;> simp [palette,swapIndex,eq]

variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]

theorem Registered.actual (g : Registered P U home O) (start : Heads T j) (n : ℕ) :
    P.bearing (home.symm (U.rim.key n)) = U.rim.bearingAt (P.system start O home) n := by
  let i := home.symm (U.rim.key n)
  change direction (P.sign (leaf i)) (palette P.t P.ref (T.colour (leafKey T i))) =
    direction (!P.sign (joint (start.tip i))) (swapIndex U.chart.reversed
      (P.tone (T.colour (leafKey T i))))
  rw [P.sign_opposite (start.across i).rev,g.mirror,palette_base]
  rfl

def Ordered (U : Developed D p) (home : Option M ≃ Label D) (a b : Limb M J) :=
  (a.marks++b.marks).map home = run U.rim.key 1 U.rim.m

omit [DecidableEq M] [DecidableEq J] in
theorem Ordered.from_tripods {i : Option M} (q : Glued T P.ink a b)
    (h : TripodOrder T P.ink (serial U home)) (head : ∃ l, a.marks++b.marks = i::l)
    (first : U.rim.key 1 = home i) : Ordered U home a b :=
  leaf_order U home q h head first

omit [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J] in
theorem Ordered.sites (walk : Ordered U home a b) (P : Pose T) :
    (P.draw (names U home) a).labels++(P.draw (names U home) b).labels =
    run U.names 1 U.rim.m := by
  have h := congrArg (List.map U.chart.label) walk
  rw [List.map_map,run_map] at h
  rw [P.marks,P.marks,←List.map_append]
  exact h

theorem Ordered.rays (walk : Ordered U home a b) (g : Registered P U home O)
    (q : Glued T P.ink a b) (anchor : a.root=P.pivot) (start : Heads T j) :
    (P.draw (names U home) a).heads true++(P.draw (names U home) b).heads false =
    run (U.rim.bearingAt (P.system start O home)) 1 U.rim.m := by
  have yes : P.sign a.root=true := by rw [anchor,P.top]
  have no : P.sign b.root=false := by rw [P.sign_opposite q.left.link,yes];rfl
  have h := congrArg (List.map (fun i => P.bearing (home.symm i))) walk
  rw [List.map_map,run_map] at h
  simp only [Function.comp_def,home.symm_apply_apply,g.actual start] at h
  rw [←yes,←no,P.bearings q.left,P.bearings q.right,←List.map_append]
  exact h

omit [DecidableEq M] [DecidableEq J] in
theorem Registered.split (g : Registered P U home O)
    (q : Glued T P.ink a b) (anchor : a.root=P.pivot) :
    let x := P.draw (names U home) a
    let y := P.draw (names U home) b
    x.Pure (grid U) true ∧ y.Pure (grid U) false ∧ x.col=y.col := by
  have yes : P.sign a.root=true := by rw [anchor,P.top]
  have no : P.sign b.root=false := by rw [P.sign_opposite q.left.link,yes];rfl
  refine ⟨yes ▸ P.pure_tree g.located q.left,no ▸ P.pure_tree g.located q.right,?_⟩
  rw [P.colour,P.colour,q.same]

end Oct.Bridge.Rooted
