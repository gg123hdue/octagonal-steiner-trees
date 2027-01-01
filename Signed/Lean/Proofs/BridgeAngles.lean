import BridgeBoundary
/- Euler counting with actual lifted angular incidences. All angles are
expressed in units pi/4. The developed polygon need not be injective. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

/-- Number of interior vertices, number of boundary vertices, number
of faces. A disk admits this count by Euler and edge incidence. -/
structure DiskCounts (inside boundary faces : Nat) : Prop where
  edges : ∃ internalEdges : Nat,
    (inside+boundary)+faces=(internalEdges+boundary)+1 ∧
    3*faces=2*internalEdges+boundary

theorem DiskCounts.double {I B F : Nat} (h : DiskCounts I B F) :
    F+2=2*I+B := by
  obtain ⟨e,a,b⟩ := h.edges
  omega

def turnTotal : List Nat → Nat
  | [] => 0
  | x::xs => x+turnTotal xs

theorem turnTotal_append (a b : List Nat) :
    turnTotal (a++b) = turnTotal a+turnTotal b := by
  induction a with
  | nil => simp [turnTotal]
  | cons x xs ih => simp [turnTotal,ih,Nat.add_assoc]

def acc : List R → R
  | [] => 0
  | x::xs => x+acc xs

theorem acc_append (a b : List R) :
    acc (a++b)=acc a+acc b := by
  induction a with
  | nil => simp only [List.nil_append,acc];grind
  | cons x xs ih => simp only [List.cons_append,acc,ih];grind

theorem acc_perm {a b : List R} (h : a.Perm b) : acc a=acc b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [acc,acc,ih]
  | swap x y zs => simp only [acc];grind
  | trans _ _ ih ig => exact ih.trans ig

theorem acc_partition {a : R} {xs : List (List R)}
    (h : ∀ ys∈xs,acc ys=a) : acc xs.flatten=a*(xs.length:R) := by
  induction xs with
  | nil => simp only [List.flatten_nil,List.length_nil,acc];grind
  | cons ys xs ih =>
    have t := ih (by intro zs z;exact h zs (by simp [z]))
    rw [List.flatten_cons,acc_append,h ys (by simp),t,List.length_cons]
    grind

inductive Bends (R : Type) [CommRing R] : List Nat → List (List R) → Prop where
  | nil : Bends R [] []
  | cons {d : Nat} {ds : List Nat} {a : List R} {as' : List (List R)}
      (load : acc a+(d:R)=4) (rest : Bends R ds as') : Bends R (d::ds) (a::as')

theorem Bends.total {ds : List Nat} {as' : List (List R)} (h : Bends R ds as') :
    ds.length=as'.length ∧ acc as'.flatten+(turnTotal ds:R)=4*(as'.length:R) := by
  induction h with
  | nil =>
    simp only [List.flatten_nil,acc,turnTotal,List.length_nil,true_and]
    grind
  | cons load _ ih =>
    rw [List.length_cons,List.length_cons,ih.1,List.flatten_cons,acc_append,turnTotal]
    have n := ih.2
    constructor
    · rfl
    · grind

/-- Each row records the actual sectors about one vertex. 'ends'
retains the fractional sector offset of the common boundary side. -/
structure Panel (R : Type) [CommRing R] (A B : Nat) (ds : List Nat) where
  triangles : List (List R)
  interior : List (List R)
  straight : List (List R)
  corners : List (List R)
  start : List R
  finish : List R
  epsilon : R
  cell : ∀ c∈triangles, c.length=3 ∧ acc c = 4
  full : ∀ v∈interior, acc v = 8
  flat : ∀ v∈straight, acc v = 4
  startAngle : acc start=(A:R)+1-epsilon
  finishAngle : acc finish=(B:R)+epsilon
  turns : Bends R ds corners
  incidence : triangles.flatten.Perm
    (interior.flatten++straight.flatten++corners.flatten++start++finish)
  disk : DiskCounts interior.length (straight.length+corners.length+2) triangles.length

theorem nat_equal {m n : Nat} (h : (m:R)=(n:R)) : m=n := by
  have e : ∀ a b : Nat, (a:R)=(b:R) → ¬a<b := by
    intro a b eq lt
    have pos := pos_intCast_of_pos (R:=R) ((b:Int)-a) (by omega)
    grind
  have l := e m n h
  have u := e n m h.symm
  omega

theorem Panel.angle {A B : Nat} {ds : List Nat} (p : Panel R A B ds) :
    turnTotal ds=1+A+B := by
  have cells := acc_partition (xs:=p.triangles) (a:=4) (fun c h => (p.cell c h).2)
  have h := acc_perm p.incidence
  rw [cells,acc_append,acc_append,acc_append,acc_append,acc_partition p.full,
    acc_partition p.flat,p.startAngle,p.finishAngle] at h
  have x := p.turns.total.2
  have ec : p.triangles.length=2*p.interior.length+p.straight.length+p.corners.length := by
    have q := p.disk.double
    omega
  rw [ec] at h
  apply nat_equal (R:=R)
  grind

end Oct.Bridge
