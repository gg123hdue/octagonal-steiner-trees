import BridgePlane
/- The 40-scaled lattice, actual clockwise rotations, and reflected index steps. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


def axisA (r s : R) : Pt R := ⟨40+(-30+20*r)*s,(-10+10*r)*s⟩
def axisB (r s : R) : Pt R := ⟨20+(-20+10*r)*s,60-20*r+(-40+30*r)*s⟩

def rot (r : R) (v w : Pt R) : Prop :=
  2*w.x=r*(v.x+v.y) ∧ 2*w.y=r*(v.y-v.x)
def spin (r : R) : Nat → Pt R → Pt R → Prop
  | 0,p,q => p=q
  | n+1,p,q => ∃ u, spin r n p u ∧ rot r u q

theorem unique_spin (r : R) {k : Nat} {p q v : Pt R}
    (h : spin r k p q) (g : spin r k p v) : q=v := by
  induction k generalizing q v with
  | zero => exact Eq.trans (show p=q from h).symm g
  | succ n ih =>
    obtain ⟨u,hu,ha,hb⟩ := h
    obtain ⟨w,hw,hc,hd⟩ := g
    have hw' := ih hu hw
    rw [←hw'] at hc hd
    apply Pt.eq <;> grind

def aSite : Site := ⟨form 40 0 (-30) 20,form 0 0 (-10) 10⟩
def bSite : Site := ⟨form 20 0 (-20) 10,form 60 (-20) (-40) 30⟩
def exactHalf (f : F) := (halfR f).add (halfR f)=f.tw
def precise (p : Site) : Prop := exactHalf (p.x.add p.y) ∧ exactHalf (p.y.sub p.x)
instance (p : Site) : Decidable (precise p) := by
  unfold precise exactHalf; infer_instance

theorem exact_steps (k : Nat) (hk : k<3) :
    precise (Disk.spin k aSite) ∧ precise (Disk.spin k bSite) := by
  have h : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases h with h|h|h <;> subst k <;> decide +kernel

theorem eval_rot (hr : r*r=2) (s : R) {p : Site} (h : precise p) :
    rot r (ev r s p) (ev r s (cw p)) := by
  have twice (f : F) (ok : exactHalf f) :
      2 * eval r s (halfR f) = r * eval r s f := by
    have q := congrArg (eval r s) ok
    rw [eval_add,ev_tw hr] at q
    grind
  obtain ⟨a,b⟩ := h
  simp only [rot,ev,cw,twice _ a,twice _ b,eval_add,eval_diff,and_self]

theorem eval_spin (hr : r*r=2) (s : R) (k : Nat) (hk : k<4) :
    spin r k (axisA r s) (ev r s (Disk.spin k aSite)) ∧
    spin r k (axisB r s) (ev r s (Disk.spin k bSite)) := by
  induction k with
  | zero =>
    simp only [spin,Disk.spin,axisA,axisB,aSite,bSite,ev,form,eval,value]
    constructor <;> apply Pt.eq <;> grind
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨u,v⟩ := exact_steps n (by omega)
    exact ⟨⟨_,a,eval_rot hr s u⟩,⟨_,b,eval_rot hr s v⟩⟩

structure Frame (r s : R) (k : Nat) where
  A : Pt R
  B : Pt R
  firstRay : spin r (k%4) (axisA r s) A
  nextRay : spin r (k%4) (axisB r s) B

variable {k : Nat}

def Frame.atIdx (f : Frame r s k) (i : Idx) : Pt R :=
  (f.A.scale (i.a:R)).plus (f.B.scale (i.b:R))

theorem Frame.eval_point (f : Frame r s k) (hr : r*r=2) (v : Idx) :
    ev r s (point k v) = f.atIdx v := by
  obtain ⟨a,b⟩ := eval_spin hr s (k%4) (by omega)
  have ha : ev r s (first k) = f.A := unique_spin r a f.firstRay
  have hb : ev r s (next k) = f.B := unique_spin r b f.nextRay
  rw [point,ev_add,ev_int,ev_int,ha,hb,Frame.atIdx]

theorem Frame.plus (f : Frame r s k) (a b : Idx) :
    f.atIdx (a.add b) = (f.atIdx a).plus (f.atIdx b) := by
  apply Pt.eq <;> simp only [Frame.atIdx,Pt.plus,Pt.scale,Idx.add] <;> grind
theorem Frame.minus (f : Frame r s k) (a b : Idx) :
    f.atIdx (a.sub b) = (f.atIdx a).minus (f.atIdx b) := by
  apply Pt.eq <;> simp only [Frame.atIdx,Pt.plus,Pt.minus,Pt.scale,Idx.sub] <;> grind

/-- Displacement from a to b in a chart with signed orientation. -/
def delta (p : Bool) (a b : Idx) := if p then b.sub a else a.sub b
def stepCode (x : Idx) : Nat :=
  if x=side 0 then 0 else if x=side 1 then 1 else if x=side 2 then 2 else
  if x=side 3 then 3 else if x=side 4 then 4 else 5
def Adjacent (a b : Idx) := ∃ j<6, b.sub a=side j
def reverseSide (a : Nat) := (a+3)%6
def reverseDir (a : Nat) := (a+4)%8
theorem code_spec {n : Nat} (hn : n<6) : stepCode (side n) = n ∧
    (⟨-(side n).a,-(side n).b⟩ : Idx)=side (reverseSide n) ∧ reverseSide n<6 := by
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst n <;> decide +kernel
theorem signed_step {a b : Idx} (adj : Adjacent a b) (p : Bool) :
    ∃ j<6, delta p a b = side j := by
  obtain ⟨j,hj,h⟩ := adj
  cases p
  · refine ⟨_,(code_spec hj).2.2,?_⟩
    rw [←(code_spec hj).2.1,←h]
    simp [delta,Idx.sub]
    grind
  · exact ⟨_,hj,h⟩
theorem actual_step {a b : Idx} (adj : Adjacent a b) (p : Bool) :
    stepCode (delta p a b)<6 ∧ side (stepCode (delta p a b))=delta p a b := by
  obtain ⟨j,hj,h⟩ := signed_step adj p
  rw [h,(code_spec hj).1]; exact ⟨hj,rfl⟩
theorem turn_step {a b : Idx} (adj : Adjacent a b) (p : Bool) :
    stepCode (delta (!p) a b)=reverseSide (stepCode (delta p a b)) := by
  have e : delta (!p) a b=⟨-(delta p a b).a,-(delta p a b).b⟩ := by
    cases p <;> simp [delta,Idx.sub] <;> grind
  obtain ⟨j,hj,h⟩ := signed_step adj p
  rw [e,h,(code_spec hj).1,(code_spec hj).2.1,(code_spec (code_spec hj).2.2).1]

theorem Frame.delta (f : Frame r s k) (p : Bool) (a b : Idx) :
    f.atIdx (delta p a b) = (f.atIdx b).localize p (f.atIdx a) := by
  cases p <;> simp [Oct.Bridge.delta,Frame.minus,Pt.localize,Pt.face]
  apply Pt.eq <;> simp only [Pt.rev,Pt.minus] <;> grind

theorem telescope (p : Bool) (a b c : Idx) :
    (delta p b c).sub (delta (!p) a b) = delta p a c := by
  cases p <;> simp [delta,Idx.sub] <;> grind
theorem telescope_end (p : Bool) (a b c : Idx) :
    (delta p a b).sub (delta (!p) b c) = delta p a c := by
  cases p <;> simp [delta,Idx.sub] <;> grind

end Oct.Bridge
