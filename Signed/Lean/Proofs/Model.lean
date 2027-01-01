import Realization
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

theorem data_of_build {x : Branch} {k : Nat} {u : R}
    (b : Build r s t k x u) : x.spec.data k = x := by
  induction b with
  | leaf => rfl
  | @node a b u v e l m orient step costs weights il im =>
    change (fork k (a.spec.data k) (b.spec.data k) e).out = _
    rw [il,im]

/-- Straight edges in the coordinates obtained by the recursive rotations.
The map on sites and on edges uses exactly the same translation. -/
structure Drawing where
  marks : List Site
  rods : List (Site × Site)
  deriving Repr

def Drawing.place (f : Site → Site) (x : Drawing) : Drawing :=
  ⟨x.marks.map f,x.rods.map fun e => (f e.1,f e.2)⟩
def Drawing.attach (x y : Drawing) (s : List (Site × Site)) : Drawing :=
  ⟨x.marks ++ y.marks,x.rods ++ y.rods ++ s⟩

def Spec.draw (k : Nat) : Spec → Drawing
  | tip _ => ⟨[ptZero],[]⟩
  | merge e a b =>
    let x := a.data k
    let y := b.data k
    let z := (fork k x y e).out.top
    let w := point k ((side e).sub x.rim.stop)
    let p := (a.draw k).place Site.rev
    let q := (b.draw k).place (fun t => w.minus t)
    p.attach q [(z,x.top.rev),(z,w.minus y.top)]
def full (k : Nat) (x y : Branch) (e : Nat) : Drawing :=
  let w := point k (displacement x e)
  let q := (y.spec.draw k).place (fun t => w.minus t)
  (x.spec.draw k).attach q [(x.top,w.minus y.top)]

abbrev XY := Q × Q
def plusXY (v w : XY) : XY := (v.1.add w.1,v.2.add w.2)
def twice (v : XY) : XY := plusXY v v
/-- All reference positions are scaled by 80. -/
def vecB : XY := (⟨0,20⟩,⟨40,20⟩)
def vecC : XY := (⟨-20,-20⟩,⟨60,0⟩)
def vecJ : XY := (⟨0,0⟩,⟨40,0⟩)
def vecW : XY := (⟨-20,-10⟩,⟨20,10⟩)
def originXY : XY := (⟨0,0⟩,⟨0,0⟩)

def reference : List XY :=
  [originXY,vecB,vecC,plusXY vecC vecB,twice vecC,plusXY (twice vecC) vecB]
def network : List (XY × XY) :=
  let j₀ := vecJ
  let j₁ := plusXY j₀ vecW
  let j₂ := plusXY j₁ vecJ
  let j₃ := plusXY j₂ vecW
  [(originXY,j₀),(vecB,j₀),(vecC,j₁),(plusXY vecC vecB,j₂),
   (twice vecC,j₃),(plusXY (twice vecC) vecB,j₃),(j₀,j₁),(j₁,j₂),(j₂,j₃)]

/-- Twice a compass isometry taking unit-price witnesses into P₆.
The input is scaled by 40. No rounding or integer division. -/
def canonical (k : Nat) (p : Site) : XY :=
  let x := sample unitQ p.x
  let y := sample unitQ p.y
  let a := (x.add y).tw
  let b := (x.sub y).tw
  if k=6 then plusXY vecB (a,b) else (a.neg,b)
def match6 (k : Nat) (x y : Branch) (e : Nat) : Bool :=
  let w := full k x y e
  let sites := w.marks.map (canonical k)
  let edges := w.rods.map fun z => (canonical k z.1,canonical k z.2)
  decide (sites.length = 6) && decide (edges.length = 9) &&
  reference.all (fun v => sites.any (fun w => decide (v = w))) &&
  network.all (fun z => edges.any (fun w => decide (z = w ∨ (z.2,z.1) = w)))
theorem first_image : match6 6 (arm6.data 6) (rest6.data 6) 0 = true := by decide +kernel
theorem second_image : match6 7 (arm7.data 7) (rest7.data 7) 2 = true := by decide +kernel

theorem image_from_pattern {k e : Nat} {x y : Branch} {u v : R}
    (d : Diagram r s t k x y e u v) (p : Pattern k x y e) :
    match6 k x y e = true := by
  have ha := data_of_build d.1
  have hb := data_of_build d.2.1
  rcases p.1 with ⟨rfl,rfl,l,m⟩|⟨rfl,rfl,l,m⟩
  · rw [l] at ha
    rw [m] at hb
    rw [←ha,←hb]
    exact first_image
  · rw [l] at ha
    rw [m] at hb
    rw [←ha,←hb]
    exact second_image


def XYvalue (r : R) (p : XY) := (value r p.1,value r p.2)
def normalize (r : R) (k : Nat) (x y : R) : R × R :=
  if k=6 then (20*r + r*(x+y), 40+20*r + r*(x-y))
  else (-(r*(x+y)),r*(x-y))

theorem canonical_evaluates (hr : r*r=2) (k : Nat) (p : Site) :
    XYvalue r (canonical k p) = normalize r k (eval r 1 p.x) (eval r 1 p.y) := by
  have ha : ∀ x y : Q, value r (x.add y) = value r x + value r y := by
    intro x y
    simp only [value,Q.add]
    grind
  have hb : ∀ x : Q, value r x.tw = r * value r x := by
    intro x
    have aux : r*((x.b:R)*r)=(x.b:R)*(r*r) := by grind
    rw [hr] at aux
    simp only [value,Q.tw]
    grind
  have sc : ∀ f, value r (sample unitQ f) = eval r 1 f := by
    intro f
    have c : value r unitQ = 1 := by simp only [value,unitQ]; grind
    rw [←sample_eval hr,c]
  have b : value r vecB.1 = 20*r := by simp only [vecB,value]; grind
  have d : value r vecB.2 = 40+20*r := by simp only [vecB,value]; grind
  by_cases h : k=6
  · simp only [canonical,normalize,h,ite_true,XYvalue,plusXY,ha,hb,eval_sub,sc,b,d]
  · simp only [canonical,normalize,h,ite_false,XYvalue,eval_neg,ha,hb,eval_sub,sc]

theorem no_repetitions :
    reference.Pairwise (fun u v => u ≠ v) ∧
    network.Pairwise (fun u v => u ≠ v ∧ u ≠ (v.2,v.1)) := by decide +kernel


/-- All six named sites and all nine unoriented line segments occur,
with cardinalities specified. The signed compass map acts on scaled
coordinates; the target is scaled by 80. -/
def IsModel (r : R) (k : Nat) (x y : Branch) (e : Nat) : Prop :=
  let d := full k x y e
  let f := fun p : Site => normalize r k (eval r 1 p.x) (eval r 1 p.y)
  d.marks.length=6 ∧ d.rods.length=9 ∧
  (∀ v ∈ reference, ∃ p ∈ d.marks, XYvalue r v = f p) ∧
  (∀ z ∈ network, ∃ p ∈ d.rods,
     (XYvalue r z.1 = f p.1 ∧ XYvalue r z.2 = f p.2) ∨
     (XYvalue r z.1 = f p.2 ∧ XYvalue r z.2 = f p.1))

theorem to_model {k e : Nat} {x y : Branch} (hr : r*r=2)
    (ok : match6 k x y e = true) : IsModel r k x y e := by
  simp only [match6,Bool.and_eq_true,decide_eq_true_eq,List.length_map] at ok
  obtain ⟨⟨⟨len,edges⟩,m⟩,n⟩ := ok
  refine ⟨len,edges,?_,?_⟩
  · intro v mem
    have h := List.all_eq_true.mp m v mem
    obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact ⟨p,hp,(congrArg (XYvalue r) (_root_.of_decide_eq_true eq)).trans (canonical_evaluates hr k p)⟩
  · intro z mem
    obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp n z mem)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    refine ⟨p,hp,?_⟩
    rcases _root_.of_decide_eq_true eq with a|a
    · subst z
      exact Or.inl ⟨canonical_evaluates hr k _,canonical_evaluates hr k _⟩
    · have x' := (congrArg Prod.fst a)
      have y' := (congrArg Prod.snd a)
      exact Or.inr ⟨(congrArg (XYvalue r) y').trans (canonical_evaluates hr k _),
        (congrArg (XYvalue r) x').trans (canonical_evaluates hr k _)⟩

end Disk
