import BridgeGrid
import BridgeCompass
/-! No extra assumption of an entry panel, contact set, abstract pressure system or signed sector choices. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open RealGeometry (unitPoint unitDrawing length)
open scoped Classical

variable {M J W : Type} [DecidableEq W] {T : Topology M J} {P : Pose T} {j : J}
variable {D : Complex W} {p : W → Plane} {U : Developed D p}
variable {a b : Limb M J} {home : Option M ≃ Label D} {O : V} {lift : Node M J → Point D}

theorem Backed.along {x y : Node M J} {e : M ⊕ J}
    (back : Backed P (pathDist D p) (asPoint D) home lift) (leg : Across T e x y) :
    pathDist D p (lift x) (lift y) ≤ P.len e := by
  rcases leg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [back.travel.sym]
    exact back.rod _
  · exact back.rod _

def LiftedWorld (P : Pose T) (D : Complex W) (p : W → Plane)
    (lift : Node M J → Point D) (O : V) :=
  ∀ x, (develop D p (lift x)).pt = P.world O x

theorem LiftedWorld.mark (world : LiftedWorld P D p lift O)
    (back : Backed P (pathDist D p) (asPoint D) home lift) (i : Label D) :
    placed D p i = P.world O (address home i) := by
  rw [←world,address,back.labels,home.apply_symm_apply,develop_vertex]
  rfl

theorem LiftedWorld.register (world : LiftedWorld P D p lift O)
    (back : Backed P (pathDist D p) (asPoint D) home lift)
    (mirror : P.ref=U.chart.reversed)
    (offset : P.translate = reflect P.ref (O-placed D p U.anchor)) :
    Registered P U home O := ⟨mirror,offset,world.mark back⟩

variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]
theorem LiftedWorld.entry (world : LiftedWorld P D p lift O)
    (back : Backed P (pathDist D p) (asPoint D) home lift)
    (g : Polygon D) (pos : Positive D p) (start : Heads T j) (i : Label D) :
    Starts D p i (leafVector (P.system start O home) i) := by
  let a := home.symm i
  let e := leafKey T a
  let z : Node M J := joint (start.tip a)
  let c := P.tone (T.colour e)
  let ray := signed (P.sign (leaf a)) (pureRay c)
  have ac : Across T e (leaf a) z := start.across _
  have endpoint : lift (leaf a)=asPoint D i := by
    rw [back.labels,show home a = i from home.apply_symm_apply _]
  have h := back.along ac
  rw [endpoint] at h
  change Starts D p i (P.world O z - P.world O (leaf a))
  have exactstep : P.world O z - P.world O (leaf a)=P.len e • ray := P.field O ac
  rw [exactstep]
  refine compass_starts g pos (direction_lt (P.sign (leaf a)) c)
    (compass_pure _ _).symm (P.positive e) h ?_
  have m : (p i.val).pt = P.world O (leaf a) := world.mark back _
  rw [world,m,exactstep]

def Short (P : Pose T) (U : Developed D p) (home : Option M ≃ Label D)
    (a b : Limb M J) :=
  let x := P.draw (names U home) a
  let y := P.draw (names U home) b
  (∀ g ∈ ledger x y, g ≤ 8) ∧ closing x y ≤ 8

theorem LiftedWorld.boundary (world : LiftedWorld P D p lift O)
    (back : Backed P (pathDist D p) (asPoint D) home lift)
    (g : Polygon D) (unit : UnitMesh D p) (pos : Positive D p)
    (seated : Registered P U home O) (pair : Glued T P.ink a b) (anchor : a.root=P.pivot)
    (walk : Ordered U home a b) (short : Short P U home a b) (start : Heads T j)
    {β : ℝ} (local_min : Pressure.Local (arms T) (address home) (P.world O) (labelDist D p) β)
    (hp : 0 < β) (hb : β ≤ alpha) (cost : (∑ e, P.len e) = Pressure.aim (Label D) β) :
    ∃ t, Parameters r U.chart.s t U.chart.run ∧
      Boundary r t U.chart.run (P.draw (names U home) a) (P.draw (names U home) b) := by
  have sites := walk.sites P
  by_cases hr : U.chart.run < 4
  · exact ⟨_,U.endpoint_params,U.endpoint hr sites⟩
  have total := (P.original_cost O).trans cost
  obtain ⟨t,G,pars,ground⟩ := U.realize (P.system start O home) g unit
    (by omega) seated.mark (world.entry back g pos start) local_min
    (address_injective home) hp hb total
  obtain ⟨hl,hu,eq⟩ := seated.split pair anchor
  exact ⟨t,pars,.generic G (U.read (P.system start O home) g ground hl hu eq sites
    (walk.rays seated pair anchor start) short)⟩

end Oct.Bridge.Rooted
