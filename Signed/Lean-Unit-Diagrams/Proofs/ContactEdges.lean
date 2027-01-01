import Band
/- Supporting forms of all model pairs. The same code for 8 compass
   normals is used here and at an ear. No approximate comparisons. -/
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Disk.ContactEdges
open Lean.Grind.OrderedRing Disk.PressureWitness
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r : R} {i j : Nat}

def site (i : Nat) := reference[i]?.getD originXY
def sector (i j : Nat) : Nat :=
  if j=i+2 then 2 else if i%2=0 then 1 else 4
def price (i j d : Nat) : Q :=
  let a := site i
  let b := site j
  let g := heading d
  (g.x.mul (b.1.sub a.1)).add (g.y.mul (b.2.sub a.2))
def gain (r : R) (i j d : Nat) :=
  let a := XYvalue r (site i)
  let b := XYvalue r (site j)
  let g := heading d
  value r g.x * (b.1-a.1) + value r g.y * (b.2-a.2)
def strict (z : Q) := z.nonneg && z.apart
def exactPair (i j : Nat) :=
  let level : Q := ⟨80,0⟩
  if j ≤ i+2 then
    Mixture.contact.contains (i,j) && decide (sector i j < 8) &&
    decide (price i j (sector i j) = level) &&
    (List.range 8).all (fun d => d == sector i j || strict (level.sub (price i j d)))
  else
    !(Mixture.contact.contains (i,j)) &&
    (List.range 8).any (fun d => strict ((price i j d).sub level))

theorem allPairs :
    (List.range 6).all (fun i => (List.range 6).all fun j =>
      decide (j≤i) || exactPair i j) = true := by decide +kernel

theorem strictly_positive (hr : r*r=2) (hp : 0≤r) {z : Q} (ok : strict z = true) :
    0 < value r z := by
  obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp ok
  have h := sign_correct r hr hp z p
  have f := value_ne r hr z q
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem price_eval (hr : r*r=2) (i j d : Nat) :
    value r (price i j d) = gain r i j d := by
  have add : ∀ a b : Q, value r (a.add b) = value r a + value r b := by
    intro a b
    simp only [value,Q.add]
    grind
  simp only [gain,price,XYvalue,add,eval_mul r hr,eval_sub]

/-- Exactly nine pairs have octagonal price 80 and for each such pair
    the active support is unique. Each nonedge admits a price above 80. -/
theorem metric (hr : r*r=2) (hp : 0≤r) (hij : i<j) (hj : j<6) :
    if j≤i+2 then
      Mixture.contact.contains (i,j) = true ∧ sector i j<8 ∧
      gain r i j (sector i j) = 80 ∧
      ∀ d<8, d ≠ sector i j → gain r i j d < 80
    else
      Mixture.contact.contains (i,j) = false ∧ ∃ d<8, 80 < gain r i j d := by
  have row := List.all_eq_true.mp allPairs i (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  have other : ¬ j ≤ i := by omega
  have lev : value r ⟨80,0⟩ = 80 := by simp only [value]; grind
  simp only [Bool.or_eq_true,decide_eq_true_eq,other,false_or] at ok
  unfold exactPair at ok
  split
  next h =>
    simp only [h,ite_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨present,bound⟩,eq⟩,unique⟩ := ok
    refine ⟨present,bound,?_,?_⟩
    · rw [←price_eval hr,eq,lev]
    intro d hd hne
    have f := List.all_eq_true.mp unique d (List.mem_range.mpr hd)
    have a : strict ((Q.mk 80 0).sub (price i j d)) = true := by
      simpa [hne] using f
    have b := strictly_positive hr hp a
    rw [eval_sub,lev,price_eval hr] at b
    grind
  next h =>
    simp only [h,ite_false,Bool.and_eq_true] at ok
    obtain ⟨d,mem,high⟩ := List.any_eq_true.mp ok.2
    have p := strictly_positive hr hp high
    rw [eval_sub,lev,price_eval hr] at p
    exact ⟨by simpa using ok.1,d,List.mem_range.mp mem,by grind⟩

def normal (r : R) (i j : Nat) : R × R :=
  let g := heading (sector i j)
  (value r g.x,value r g.y)

def inc (w : Weights R) : List (Nat × Nat × R) :=
  [(0,1,w.e01),(0,2,w.e02),(1,2,w.e12),(1,3,w.e13),(2,3,w.e23),
   (2,4,w.e24),(3,4,w.e34),(3,5,w.e35),(4,5,w.e45)]

def contribution (r : R) (a : Nat) (z : Nat × Nat × R) : R × R :=
  let (i,j,y) := z
  let c := if a=i then y else if a=j then -y else 0
  let g := normal r i j
  (g.1*c,g.2*c)

def add (z v : R × R) := (z.1+v.1,z.2+v.2)
def load (r : R) (w : Weights R) (a : Nat) : R × R :=
  ((inc w).map (contribution r a)).foldr add (0,0)

omit [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem contact_order (w : Weights R) :
    (inc w).map (fun x => (x.1,x.2.1)) = Mixture.contact := rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Assemble endpoint loads from all nine incidence columns separately.
    No symmetry is imposed on the nine variables. -/
theorem assemble (r : R) (w : Weights R) :
    (List.range 6).map (fun a => ContactFrame.timesTwenty (load r w a)) =
    ContactFrame.pairRows (demands r w) (demands r (reverse w)) := by
  rw [show List.range 6=[0,1,2,3,4,5] from rfl]
  simp [List.map,load,List.foldr,inc,add,contribution,normal,sector,heading,value,Q.neg,
    ContactFrame.timesTwenty,ContactFrame.pairRows,ContactFrame.neg,demands,reverse]
  grind

def fullSystem (r t : R) (k : Nat) (x y : Branch) (e : Nat) (w : Weights R) :=
  (ContactFrame.lookup k x y e).map (Option.map (ContactFrame.read r t)) =
    (List.range 6).map (fun a => ContactFrame.timesTwenty (load r w a))

theorem force_law (hr : r*r=2) (hp : 0≤r) {s t u v : R}
    {k e : Nat} {x y : Branch} (d : Diagram r s t k x y e u v)
    (p : Pattern k x y e) (w : Weights R) :
    fullSystem r t k x y e w ↔ t+t=2-r ∧ w=solution r := by
  unfold fullSystem
  rw [assemble]
  exact ContactFrame.pressure hr hp d p w

#print axioms Disk.ContactEdges.metric
#print axioms Disk.ContactEdges.force_law
end Disk.ContactEdges
