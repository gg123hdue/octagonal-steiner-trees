import Measured
/- Exact coordinates in the actual scalar ring. All input coordinates
   and lengths have already been multiplied by 40. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


structure Pt (R : Type) where
  x : R
  y : R

def origin : Pt R := ⟨0,0⟩
def Pt.val (v : Pt R) : R × R := (v.x,v.y)
def Pt.plus (v w : Pt R) : Pt R := ⟨v.x+w.x,v.y+w.y⟩
def Pt.minus (v w : Pt R) : Pt R := ⟨v.x-w.x,v.y-w.y⟩
def Pt.rev (v : Pt R) : Pt R := ⟨-v.x,-v.y⟩
def Pt.scale (v : Pt R) (a : R) : Pt R := ⟨a*v.x,a*v.y⟩
def Pt.cross (v w : Pt R) : R := v.x*w.y-v.y*w.x
def Pt.face (p : Pt R) (pos : Bool) : Pt R := if pos then p else p.rev
def Pt.localize (p : Pt R) (pos : Bool) (base : Pt R) : Pt R :=
  (p.minus base).face pos
theorem Pt.eq {v w : Pt R} (a : v.x=w.x) (b : v.y=w.y) : v=w := by
  cases v; cases w
  simp_all

def ev (r s : R) (x : Site) : Pt R := ⟨eval r s x.x,eval r s x.y⟩
def normVec (r : R) (x : Normal) : Pt R := ⟨value r x.x,value r x.y⟩
theorem ev_zero (r s : R) : ev r s ptZero = origin := by
  apply Pt.eq <;> simp only [origin,ev,ptZero,zero,form,eval,value] <;> grind
theorem ev_add (r s : R) (v w : Site) :
    ev r s (v.plus w) = (ev r s v).plus (ev r s w) := by
  simp only [ev,Site.plus,Pt.plus,eval_add]
theorem ev_sub (r s : R) (v w : Site) :
    ev r s (v.minus w) = (ev r s v).minus (ev r s w) := by
  simp only [ev,Site.minus,Pt.minus,eval_diff]
theorem ev_rev (r s : R) (v : Site) :
    ev r s v.rev = (ev r s v).rev := by
  simp only [ev,Site.rev,Pt.rev,eval_opposite]

theorem eval_times (r s : R) (k : Int) (a : F) :
    eval r s (a.times k) = (k:R)*eval r s a := by
  simp only [F.times,eval,value,Q.times]
  grind
theorem ev_int (r s : R) (k : Int) (v : Site) :
    ev r s (v.byInt k) = (ev r s v).scale (k:R) := by
  simp only [ev,Site.byInt,Pt.scale,eval_times]
theorem ev_tw (hr : r*r=2) (s : R) (a : F) :
    eval r s a.tw = r * eval r s a := by
  have aux (q : Q) : value r q.tw = r * value r q := by
    simp only [value,Q.tw]
    have h : r*((q.b:R)*r)=(q.b:R)*(r*r) := by grind
    rw [hr] at h
    grind
  simp only [F.tw,eval,aux]
  grind
theorem ev_mul (hr : r*r=2) (s : R) (a : F) (v : Q) :
    eval r s (a.mul v) = eval r s a * value r v := by
  simp only [eval,F.mul,eval_mul r hr]
  grind
theorem ev_act (hr : r*r=2) (s : R) (a : F) (v : Normal) :
    ev r s (act a v) = (normVec r v).scale (eval r s a) := by
  simp only [ev,act,ev_mul hr s,normVec,Pt.scale]
def det (p : Pt R) (i : Nat) : R :=
  match i with
  | 0 => -p.y
  | 1 => p.x+p.y
  | _ => -p.x
theorem ev_diag (r s : R) (p : Site) (i : Nat) :
    eval r s (diag p i) = det (ev r s p) i := by
  match i with
  | 0 => exact eval_opposite r s _
  | 1 => exact eval_add r s _ _
  | _+2 => exact eval_opposite r s _

/-- Signed components are measured in multiples of W_1=(-1,1), not of its
normalization. Thus this formulation also works without division by two. -/
def arm (i : Nat) (a : R) : Pt R :=
  match i with
  | 0 => ⟨a,0⟩
  | 1 => ⟨-a,a⟩
  | _ => ⟨0,-a⟩
def fee (r : R) (i : Nat) (a : R) := if i=1 then r*a else a

theorem ev_project (r s : R) (a : F) (i : Nat) :
    ev r s (project a i) = arm i (eval r s a) := by
  have z : eval r s zero = 0 := congrArg Pt.x (ev_zero r s)
  match i with
  | 0 => simp only [project,ev,arm,z]
  | 1 => simp only [project,ev,arm,eval_opposite]
  | _+2 => simp only [project,ev,arm,z,eval_opposite]
theorem ev_cost (hr : r*r=2) (s : R) (a : F) (i : Nat) :
    eval r s (cost a i) = fee r i (eval r s a) := by
  simp only [cost,fee,beq_iff_eq]
  split <;> simp only [ev_tw hr]

open Classical in
noncomputable def magnitude (a : R) := if 0≤a then a else -a
open Classical in
noncomputable def oct (r : R) (x : Pt R) :=
  let a := magnitude x.x
  let b := magnitude x.y
  if a≤b then b+(r-1)*a else a+(r-1)*b

theorem oct_arm {a : R} (ha : 0<a) (r : R) (i : Nat) (p : Bool) :
    oct r ((arm i a).face p) = fee r i a := by
  match i with
  | 0 | 1 | _+2 =>
    cases p <;> simp [oct,magnitude,Pt.face,Pt.rev,arm,fee,
      show 0≤a by grind,show ¬0≤-a by grind,show ¬a≤0 by grind,show -(0:R)=0 by grind,show - -a=a by grind] <;> grind

theorem strict_fee (hr : r*r=2) (hp : 0≤r) {a : R} (ha : 0<a) (i : Nat) :
    0 < fee r i a := by
  have h : 0<r := by grind
  unfold fee; split
  · exact mul_pos h ha
  · exact ha

theorem det_arms (i j : Nat) (hi : i<3) (hj : j = (i+1)%3) (a b : R) :
    det ((arm i a).minus (arm j b)) j = a ∧
    det ((arm i a).minus (arm j b)) i = b := by
  subst j
  have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi' with h|h|h <;> subst i <;> simp [arm,Pt.minus,det] <;> grind
theorem det_aligned (i : Nat) (hi : i<3) (a : R) :
    det (arm i a) i = 0 ∧ det (arm i a) ((i+1)%3) = a := by
  have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi' with h|h|h <;> subst i <;> simp [arm,det] <;> grind

end Oct.Bridge
