import OctExampleCross
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane}


def start : ℕ → Pair
  | 1 => ((0,4*mag),( -8*mag, -12*mag))
  | 2 => ((-32*(mag/7),48*(mag/7)),(-48*(mag/7),-96*(mag/7)))
  | 3 => ((8*(mag/41)*24,-8*(mag/41)),(-8*(mag/41)*60,-8*(mag/41)*59))
  | _ => ((16*mag,-8*mag),(176*(mag/7),-264*(mag/7)))

def speed : ℕ → Alg
  | 1 => (mag,0)
  | 2 => (2*(mag/7),4*(mag/7))
  | 3 => (4*(mag/41),34*(mag/41))
  | _ => (-8*(mag/7),12*(mag/7))

def adjusted (active twist : Bool) (size : ℤ) (slope : Alg) : Alg :=
  if active then if twist then sint size-slope else sint size+slope else sint size

def stem (n : ℕ) (active twist : Bool) : Pose :=
  ⟨if active then start n else ((0,0),(0,0)),adjusted active twist (10000*mag) (speed n),.axis,twist⟩

def wing (n : ℕ) (active twist : Bool) : Side :=
  let zero := Side.seed (stem n active twist)
  let b1 := if 4≤n then zero.attach 1 (adjusted active twist (8000*mag) (-2*(mag/5),0)) .exchange else zero
  let b4 := if 3≤n then b1.attach 4 (adjusted active twist (10000*mag) (-2*(mag/3),0)) .minusExchange else b1
  if 2≤n then b4.attach 5 (adjusted active twist (1000*mag)
    (if n=2 then (-(mag/2),0) else (-9*(mag/10),0))) .angled else b4

def plans (n : ℕ) (active : Bool) :=
  (wing n active false).list ++ (wing n active true).list

def crossOK (n : ℕ) (active : Bool) :=
  let L := wing n active false
  let R := wing n active true
  L.audit && R.audit && decide (L.root.anchor=R.root.anchor) &&
    crosses L.root.anchor L.rows R.rows

theorem build_ok (n : ℕ) (active : Bool) (pass : crossOK n active) :
    ∃ s A, Layout s A (tree (plans n active)) ∧ decode (wing n active false).root.anchor ∈ s ∧
      Room (tree (plans n active)) err := by
  simp only [crossOK,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨ok1,ok2⟩,same⟩,cost⟩ := pass
  exact ((wing n active false).correct ok1).meet ((wing n active true).correct ok2) same cost

def layoutAudit (j : ℕ) := crossOK j false && crossOK j true
set_option maxHeartbeats 25000000
theorem audit1 : layoutAudit 1 := by decide +kernel
theorem audit2 : layoutAudit 2 := by decide +kernel
theorem audit3 : layoutAudit 3 := by decide +kernel
theorem audit4 : layoutAudit 4 := by decide +kernel
end Oct.Example
#print axioms Oct.Example.audit1
#print axioms Oct.Example.audit2
#print axioms Oct.Example.audit3
#print axioms Oct.Example.audit4
