import Mixture

/- Reconcile the directions of actual recursive drawings with the six
   equations in PressureWitness. All coordinates are normalized at scale
   80. The normalizing map on forces has no translational term. -/
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Disk.ContactFrame
open Lean.Grind.OrderedRing Disk.PressureWitness
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t u v : R} {k e : Nat} {x y : Branch}

def turn (k : Nat) (z : Site) : Site :=
  let a := (z.x.add z.y).tw
  ⟨if k=6 then a else a.neg, (z.x.sub z.y).tw⟩

def read (r t : R) (z : Site) := (eval r t z.x,eval r t z.y)

theorem turn_rule (hr : r*r=2) (k : Nat) (z : Site) (t : R) :
    read r t (turn k z) =
      (if k=6 then r*(eval r t z.x+eval r t z.y) else -(r*(eval r t z.x+eval r t z.y)),
       r*(eval r t z.x-eval r t z.y)) := by
  have q : ∀ c : Q, value r c.tw = r * value r c := by
    intro c
    have aux : r*((c.b:R)*r)=(c.b:R)*(r*r) := by grind
    rw [hr] at aux
    simp only [value,Q.tw]
    grind
  have f : ∀ z : F, eval r t z.tw = r * eval r t z := by
    intro z
    simp only [eval,F.tw,q]
    grind
  by_cases h : k=6 <;> simp only [turn, read, h, ite_true, ite_false, eval_opposite, f, eval_add, eval_diff]

/-- Orient the second component exactly as in full, then use the firstLoad
    function from the ear test. The list of keys is never sorted by force. -/
def table (k : Nat) (x y : Branch) (e : Nat) : List (XY × Site) :=
  let dots := (full k x y e).marks.map (canonical k)
  let dirs := x.rim.dirs ++ y.rim.dirs.map (fun i => (i+4)%8)
  dots.zip (dirs.map fun i => turn k (firstLoad i))

/-- Look up all six forces by the reference coordinates. A missing key
    produces none and so cannot satisfy the equations below. -/
def lookup (k : Nat) (x y : Branch) (e : Nat) :=
  let entries := table k x y e
  reference.map fun v => (entries.find? (fun p => decide (p.1=v))).map Prod.snd

def armA (k : Nat) : Site :=
  let a := form 80 (-80) 0 80
  ⟨if k=6 then a else a.neg, form 80 0 0 0⟩
def armB (k : Nat) : Site :=
  if k=6 then ⟨form 0 (-40) 0 (-40),form 0 (-40) 0 40⟩
  else ⟨form 80 (-120) 0 40,form (-80) 40 0 (-40)⟩

def model (k : Nat) :=
  let a := armA k
  let b := armB k
  [some a,some b,some b.rev,some b,some b.rev,some a.rev]

theorem recovered (d : Diagram r s t k x y e u v) (p : Pattern k x y e) :
    (table k x y e).length=6 ∧ lookup k x y e = model k := by
  have hx := data_of_build d.1
  have hy := data_of_build d.2.1
  rcases p.1 with ⟨rfl,rfl,l,m⟩|⟨rfl,rfl,l,m⟩ <;>
    rw [l] at hx <;> rw [m] at hy <;> rw [←hx,←hy] <;> decide +kernel

def timesTwenty (v : R × R) := some (20*v.1,20*v.2)
def neg (v : R × R) := (-v.1,-v.2)
def pairRows (l h : Triple R) :=
  [timesTwenty l.1,timesTwenty l.2.1,timesTwenty l.2.2,timesTwenty (neg h.2.2),
   timesTwenty (neg h.2.1),timesTwenty (neg h.1)]

/-- Equality of all six actual loads at the two orientations. The
    pressures in demands are fourfold, whereas lookup returns 80-fold
    forces. The target uses the nine contact normals in model order. -/
def supports (r t : R) (k : Nat) (x y : Branch) (e : Nat) (w : Weights R) : Prop :=
  (lookup k x y e).map (Option.map (read r t)) =
    pairRows (demands r w) (demands r (reverse w))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem evaluate_model (r t : R) (k : Nat) :
    (model k).map (Option.map (read r t)) =
    pairRows (forces r (firstForce r t (k==6))) (forces r (firstForce r t (k==6))) := by
  by_cases h : k=6
  · subst k
    simp only [model,armA,armB,ite_true,read,Site.rev,form,eval,value,Q.neg,F.neg,
      List.map_cons,List.map_nil,Option.map_some,List.cons.injEq,Option.some.injEq,
      firstForce,forces,show (6==6) = true from rfl,pairRows,timesTwenty,neg,Prod.mk.injEq]
    grind
  · have f : (k==6)=false := by simp [h]
    simp only [model,armA,armB,h,f,ite_false,read,Site.rev,form,eval,value,Q.neg,F.neg,
      List.map_cons,List.map_nil,Option.map_some,List.cons.injEq,Option.some.injEq,
      firstForce,forces,pairRows,timesTwenty,neg,Prod.mk.injEq]
    grind

theorem cancel {a b c d : Triple R} (eq : pairRows a b = pairRows c d) :
    a=c ∧ b=d := by
  rcases a with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  rcases b with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  rcases c with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  rcases d with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  simp only [pairRows,timesTwenty,neg,List.cons.injEq,Option.some.injEq,Prod.mk.injEq] at eq ⊢
  grind

theorem iff_balanced (d : Diagram r s t k x y e u v) (p : Pattern k x y e)
    (w : Weights R) :
    supports r t k x y e w ↔ balanced r (firstForce r t (k==6)) w := by
  unfold supports
  rw [(recovered d p).2, evaluate_model]
  constructor
  · intro eq
    exact cancel eq.symm
  · intro h
    rw [h.1,h.2]

/-- The prescribed contact equilibrium of either pattern has exactly
    one solution. The complete pressures are not hypotheses of Build. -/
theorem pressure (hr : r*r=2) (hp : 0≤r)
    (d : Diagram r s t k x y e u v) (p : Pattern k x y e)
    (w : Weights R) :
    supports r t k x y e w ↔ t+t=2-r ∧ w=solution r := by
  rw [iff_balanced d p]
  have h := full_compatibility (t:=t) hr hp (k==6)
  constructor
  · intro ok
    exact ⟨h.mp ⟨w,ok⟩,weights_unique hr hp ok⟩
  · rintro ⟨ht,rfl⟩
    obtain ⟨a,ha⟩ := h.mpr ht
    rw [← weights_unique hr hp ha]
    exact ha

theorem examples (hr : r*r=2) (hp : 0≤r) (ht : t+t=2-r) :
    (∃ x y u v, Diagram r 1 t 6 x y 0 u v ∧
      buildCost r 1 6 x y 0 u v = allowance r x y ∧ supports r t 6 x y 0 (solution r)) ∧
    (∃ x y u v, Diagram r 1 t 7 x y 2 u v ∧
      buildCost r 1 7 x y 2 u v = allowance r x y ∧ supports r t 7 x y 2 (solution r)) := by
  obtain ⟨⟨a,b,f,g,d,p,h⟩,⟨c,l,i,j,q,n,o⟩⟩ := both_pressure_examples hr hp ht
  exact ⟨⟨a,b,f,g,d,h,(pressure hr hp d p _).mpr ⟨ht,rfl⟩⟩,
    ⟨c,l,i,j,q,o,(pressure hr hp q n _).mpr ⟨ht,rfl⟩⟩⟩

#print axioms Disk.ContactFrame.turn_rule
#print axioms Disk.ContactFrame.pressure
#print axioms Disk.ContactFrame.examples
end Disk.ContactFrame
