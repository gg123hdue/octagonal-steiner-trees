import Linking
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

set_option linter.unusedSectionVars false

def directions : List Nat := [0,1,2,3,4,5]
def Eligible (x y : Branch) : Bool :=
  x.rim.dirs.length == 2 && 2 ≤ y.rim.dirs.length && x.col == y.col
def displacement (x : Branch) (e : Nat) := x.rim.stop.add (side e)
def returns (x y : Branch) (e : Nat) : Bool :=
  directions.any (fun d => decide (y.rim.stop.sub (displacement x e) = side d))

structure Bar where
  offset : F
  price : F
  availL : F
  availR : F
  gain : F
  deriving Repr
def bridge (k : Nat) (x y : Branch) (e : Nat) : Bar :=
  let m := ((point k (displacement x e)).minus x.top).minus y.top
  let z := cost (diag m ((x.col+1)%3)) x.col
  ⟨diag m x.col,z,x.credit.sub z,y.credit.sub z,((x.credit.add y.credit).sub cap).sub z⟩
def Bar.tests (b : Bar) :=
  [weak b.offset,weak b.offset.neg,weak b.availL,weak b.availR,weak b.gain,strong b.price]

/-- Positions from consecutive steps, in lattice coordinates. -/
def follow (start : Idx) : List Nat → List Idx
  | [] => [start]
  | j::rest => start :: follow (start.add (side j)) rest
def itinerary (x y : Branch) (e : Nat) :=
  follow ⟨0,0⟩ x.rim.sides ++
  follow (displacement x e) (y.rim.sides.map fun a => (a+3)%6)

def model (k : Nat) : List Idx :=
  if k=6 then [⟨0,0⟩,⟨0,-1⟩,⟨1,-1⟩,⟨2,-1⟩,⟨2,0⟩,⟨1,0⟩]
  else [⟨0,0⟩,⟨0,1⟩,⟨-1,2⟩,⟨-2,3⟩,⟨-2,2⟩,⟨-1,1⟩]


open Spec
def arm6 := merge 4 (tip 0) (tip 1)
def arm7 := merge 1 (tip 1) (tip 2)
def rest6 := merge 3 (tip 0) (merge 3 arm6 (tip 0))
def rest7 := merge 2 (merge 2 (tip 2) arm7) (tip 2)

def Pattern (k : Nat) (x y : Branch) (e : Nat) : Prop :=
  ((k=6 ∧ e=0 ∧ x.spec=arm6 ∧ y.spec=rest6) ∨
   (k=7 ∧ e=2 ∧ x.spec=arm7 ∧ y.spec=rest7)) ∧
  x.rim.dirs.length=2 ∧ y.rim.dirs.length=4 ∧ itinerary x y e = model k

instance (k : Nat) (x y : Branch) (e : Nat) : Decidable (Pattern k x y e) := by
  unfold Pattern
  infer_instance

def Checks (r s t : R) (k : Nat) (x y : Branch) (e : Nat) : Prop :=
  Reach r s t k x ∧ Reach r s t k y ∧ Realizes r s (sPhase k) ∧
  Eligible x y = true ∧ e < 6 ∧ returns x y e = true ∧
  Realizes r s (bridge k x y e).tests
def Rigid (r s : R) (k : Nat) (x y : Branch) (e : Nat) : Prop :=
  s=1 ∧ eval r s (bridge k x y e).gain = 0 ∧ Pattern k x y e

def endTest (k : Nat) (x y : Box) (e : Nat) :=
  prevSh k x y ++ (bridge k x.br y.br e).tests

def verifyEnd (k : Nat) (x y : Box) (e h : Nat) : Bool :=
  if !returns x.br y.br e then true
  else if h < 65536 then exclude (endTest k x y e) h
  else
    let t := h-65536
    decide (Pattern k x.br y.br e) &&
    enclose (endTest k x y e) ⟨last,last⟩ (t%17179869184) &&
    derives (endTest k x y e) (bridge k x.br y.br e).gain.neg (t/17179869184)
def verifyAllEnds (k : Nat) (x y : Box) (h : Nat) : Bool :=
  if !Eligible x.br y.br then true
  else if h < 131072 then deadPair k x y h
  else directions.all fun e => verifyEnd k x y e (((h-131072)/2^(52*e))%2^52)

attribute [local instance] Semiring.natCast Ring.intCast
theorem parameter_one (h : Span.accepts r s ⟨last,last⟩) : s=1 := by
  simp only [Span.accepts,eval,last,form,value] at h
  grind

theorem ends_sound (hr : r*r=2) (hp : 0≤r) {k : Nat} {x y : Box} {e h : Nat}
    (ok : verifyAllEnds k x y h = true)
    (p : fits r s t x) (q : fits r s t y) (m : Checks r s t k x.br y.br e) :
    Rigid r s k x.br y.br e := by
  obtain ⟨_,_,ph,allowed,lt,back,ineq⟩ := m
  have hs : Realizes r s (prevSh k x y) :=
    combine (combine (Span.gives p.1) (Span.gives q.1)) ph
  have ht : Realizes r t (prevFt x y) := combine (Span.gives p.2) (Span.gives q.2)
  have he : Realizes r s (endTest k x y e) := combine hs ineq
  simp only [verifyAllEnds,allowed,Bool.not_true,Bool.false_eq_true,ite_false] at ok
  split at ok
  · exfalso
    unfold deadPair at ok
    split at ok
    · exact exclude_sound hr hp ok hs
    · exact exclude_sound hr hp ok ht
  · have mem : e ∈ directions := by simp [directions]; omega
    have lastCheck := List.all_eq_true.mp ok e mem
    simp only [verifyEnd,back,Bool.not_true,Bool.false_eq_true,ite_false] at lastCheck
    split at lastCheck
    · exact False.elim (exclude_sound hr hp lastCheck he)
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at lastCheck
      obtain ⟨⟨good,lo⟩,hi⟩ := lastCheck
      have hn := derives_sound hr hp hi he
      rw [eval_opposite] at hn
      refine ⟨parameter_one (enclose_sound hr hp lo he),?_,good⟩
      have hz : 0 ≤ eval r s (bridge k x.br y.br e).gain :=
        (ineq (weak (bridge k x.br y.br e).gain) (by simp [Bar.tests])).1
      grind


def allRight (k : Nat) (x : Box) : List Box → List Nat → Bool
  | [], _ => true
  | y::ys, h::hs => verifyAllEnds k x y h && allRight k x ys hs
  | _::_, [] => false

def allLeft (k : Nat) (ys : List Box) : List Box → List (List Nat) → Bool
  | [], _ => true
  | x::xs, hints =>
    if x.br.rim.dirs.length=2 then
      allRight k x ys (hints.headD []) && allLeft k ys xs hints.tail
    else allLeft k ys xs hints

theorem allRight_sound {k : Nat} {x y : Box} {ys : List Box} {h : List Nat}
    (ok : allRight k x ys h = true) (m : y ∈ ys) : ∃ a, verifyAllEnds k x y a = true := by
  induction ys generalizing h with
  | nil => contradiction
  | cons w ys ih =>
    cases h with
    | nil => contradiction
    | cons a hs =>
      simp only [allRight,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp m with m|m
      · exact ⟨a,m.symm ▸ ok.1⟩
      · exact ih ok.2 m

def Scanned (k : Nat) (xs ys : List Box) :=
  ∀ x ∈ xs, x.br.rim.dirs.length=2 → ∀ y ∈ ys, ∃ a, verifyAllEnds k x y a = true
theorem allLeft_sound {k : Nat} {xs ys : List Box} (h : List (List Nat))
    (ok : allLeft k ys xs h = true) : Scanned k xs ys := by
  intro x m len y hy
  induction xs generalizing h with
  | nil => contradiction
  | cons w xs ih =>
    simp only [allLeft] at ok
    split at ok
    · simp only [Bool.and_eq_true] at ok
      rcases List.mem_cons.mp m with a|a
      · subst w
        exact allRight_sound ok.1 hy
      · exact ih _ ok.2 a
    next ne =>
      rcases List.mem_cons.mp m with a|a
      · rw [←a] at ne
        contradiction
      · exact ih _ ok a

def Locked (r s t : R) (k : Nat) :=
    ∀ x y e, Checks r s t k x y e → Rigid r s k x y e
theorem closed_system {k : Nat} {tbl : List Box} {ps : Links}
    (seeds : Seeds k tbl) (p : Thin k tbl tbl ps) (q : Complete k tbl ps)
    (fin : Scanned k tbl tbl) (hr : r*r=2) (hp : 0≤r) :
    Locked r s t k := by
  intro a b e h
  have cl : Closed r s t k tbl := reachable_boxed hr hp h.2.2.1 seeds p q
  obtain ⟨x,mx,rfl,hx⟩ := cl a h.1
  obtain ⟨y,my,rfl,hy⟩ := cl b h.2.1
  have eligible := h.2.2.2.1
  simp only [Eligible,Bool.and_eq_true,beq_iff_eq] at eligible
  obtain ⟨_,ok⟩ := fin x mx eligible.1.1 y my
  exact ends_sound hr hp ok hx hy h
theorem seeds_cert {k : Nat} {xs : List Box}
    (a : xs.take 3 = [seedCell k 0,seedCell k 1,seedCell k 2]) : Seeds k xs := by
  intro i hi
  apply List.mem_of_mem_take (i:=3)
  rw [a]
  have b : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases b with b|b|b <;> simp [b]

end Disk
