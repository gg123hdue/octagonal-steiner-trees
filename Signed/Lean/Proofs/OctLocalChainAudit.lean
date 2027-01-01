import OctLocalChainBeam

/-! Finite certificates for all contacts with the added tail. -/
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


open Oct.Proximity Oct.Model Oct.Switch Oct.LocalBound Oct.GridProof
variable {i j v w : Grid} {C U : Finset Grid}



def goalPose (n : ℕ) (e : Bool) : Pose :=
  if 2≤n then armPose (stem n e false) 5 (adjusted e false (1000*mag)
    (if n=2 then (-(mag/2),0) else (-9*(mag/10),0))) .angled else stem n e false

def child (h : Pose) : Pose :=
  ⟨h.atN 5,sint (100*mag),h.frame,h.twist⟩

def ceilingPrice : Alg := prod (sint 16) (sint (10010*mag))

def belongs (h : Pose) (x : Pair) : Bool := tips.any fun i => decide (x=h.atN i)

def tollAt (h : Pose) (x : Pair) : Alg :=
  if belongs h x then h.radius else ceilingPrice

def testMark (h : Pose) (x : Pair) : Bool :=
  let tail := child h
  let step := tail.atN 5-tail.anchor
  decide (x=h.atN 5) || tips.all (fun j => beam (tail.atN j-x) step (tollAt h x))

def testSide (n : ℕ) (e : Bool) : Bool :=
  let h := goalPose n e
  let L := plans n e
  (child h).safe && between (child h).radius h.radius &&
    between h.radius ceilingPrice && L.all fun a =>
      between a.radius ceilingPrice && tips.all fun i => testMark h (a.atN i)

def chainCheck (n : ℕ) : Bool :=
  testSide n false && testSide n true && below ((goalPose n false).atN 5-(goalPose n true).atN 5) price

set_option maxHeartbeats 60000000
theorem auditPath1 : chainCheck 1 := by decide +kernel
theorem auditPath2 : chainCheck 2 := by decide +kernel
theorem auditPath3 : chainCheck 3 := by decide +kernel
theorem auditPath4 : chainCheck 4 := by decide +kernel
end Oct.Example
#print axioms Oct.Example.auditPath4
