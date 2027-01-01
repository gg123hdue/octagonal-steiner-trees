import OctExampleExact

/-! Degree-independent encoding. Distances are tested on integer pairs.
The map back to physical coordinates is a proved block similarity. -/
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


def fid : ℕ → Plane
  | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | 5 => p₅
  | 6 => J₀ | 7 => J₁ | 8 => J₂ | _ => J₃

def raw : ℕ → Pair
  | 0 => ((0,0),(0,0))
  | 1 => ((0,2),(4,2))
  | 2 => ((-2,-2),(6,0))
  | 3 => ((-2,0),(10,2))
  | 4 => ((-4,-4),(12,0))
  | 5 => ((-4,-2),(16,2))
  | 6 => ((0,0),(4,0))
  | 7 => ((-2,-1),(6,1))
  | 8 => ((-2,-1),(10,1))
  | _ => ((-4,-2),(12,2))

def tips : List ℕ := [0,1,2,3,4,5]
def allRods : List (ℕ × ℕ) := [(0,6),(1,6),(2,7),(3,8),(4,9),(5,9),(6,7),(7,8),(8,9)]

theorem raw_eq (i : ℕ) : readV (raw i)= (8:ℝ) • (fid i).pt := by
  by_cases small : i<9
  · interval_cases i <;> ext <;>
      norm_num [readV,raw,fid,val,p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.b,Model.c,Model.w] <;> ring
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ i by omega)
  rw [Nat.add_comm]
  ext <;> norm_num [readV,raw,fid,val,J₀,J₁,J₂,J₃,Model.w] <;> ring

theorem coded_tip (x : Plane) : x ∈ Six.terminals ↔ ∃ i ∈ tips, x=fid i := by
  rw [← check_terminals]
  simp [tips,Model.six,fid]

theorem coded_rods (a : Block) : a.rods =
    allRods.map (fun e => (a.place (fid e.1),a.place (fid e.2))) := by
  simp [Block.rods,← check_arms,Model.arms,push,allRods,fid]

inductive Face where
  | axis | exchange | minusExchange | angled
  deriving DecidableEq

def Face.act : Face → V → V
  | .axis => id
  | .exchange => fun v => (v.2,v.1)
  | .minusExchange => fun v => -(v.2,v.1)
  | .angled => fun v => (-(cw v).1,(cw v).2)

theorem Face.move (w : Face) : Move w.act := by
  cases w
  · exact .base
  · exact swap_move
  · exact neg_move.comp swap_move
  exact flipX_move.comp cw_move

def Face.send (w : Face) (p : Pair) : Pair :=
  match w with
  | .axis => p+p
  | .exchange => (p.2+p.2,p.1+p.1)
  | .minusExchange => (-(p.2+p.2),-(p.1+p.1))
  | .angled => (-prod (0,1) (p.1+p.2),prod (0,1) (p.2-p.1))

theorem Face.send_eq (w : Face) (p : Pair) : readV (w.send p)=(2:ℝ) • w.act (readV p) := by
  cases w <;> ext <;> simp [send,act,cw,readV,val_prod,val_add,val_neg,val_sub,
    show val (0,1)=r by simp [val],u] <;> ring

structure Pose where
  anchor : Pair
  height : Alg
  frame : Face
  twist : Bool

def Pose.rot (a : Pose) (v : V) := if a.twist then -(a.frame.act v) else a.frame.act v
theorem Pose.move (a : Pose) : Move a.rot := by
  unfold rot
  by_cases h : a.twist
  · simp only [h,ite_true];exact neg_move.comp a.frame.move
  simp only [h,ite_false];exact a.frame.move

def Pose.atN (a : Pose) (i : ℕ) : Pair :=
  a.anchor + timesV a.height (if a.twist then -a.frame.send (raw i) else a.frame.send (raw i))

def Pose.radius (a : Pose) : Alg := prod (sint 16) a.height
def Pose.safe (a : Pose) : Bool := between (prod (sint 80) price) a.radius

theorem Pose.valid (a : Pose) (ok : a.safe) : 80*err ≤ amount a.radius := by
  have h := between_sound ok
  rw [val_prod,val_int] at h
  unfold amount
  norm_num at h
  linarith only [mul_le_mul_of_nonneg_left h unit_pos.le,rate]

def Pose.realize (a : Pose) : Block :=
  ⟨coord a.anchor,max (80*err) (amount a.radius),lt_of_lt_of_le (by have := err_pos;linarith) (le_max_left _ _),
   a.rot,a.move⟩

theorem Pose.size (a : Pose) (ok : a.safe) : a.realize.scale=amount a.radius :=
  max_eq_right (a.valid ok)

theorem Pose.base_eq (a : Pose) (i : ℕ) :
    readV (if a.twist then -a.frame.send (raw i) else a.frame.send (raw i)) =
      (16:ℝ) • a.rot (fid i).pt := by
  rw [show (16:ℝ)=2*8 by norm_num]
  unfold rot;split <;> simp only [read_neg,Face.send_eq,raw_eq,a.frame.move.scalar,
    mul_smul,smul_neg]

theorem Pose.place (a : Pose) (ok : a.safe) (i : ℕ) :
    a.realize.place (fid i) = decode (a.atN i) := by
  apply Plane.ext
  change coord a.anchor + a.realize.scale • a.rot (fid i).pt = coord (a.atN i)
  rw [a.size ok,Pose.atN,coord_add]
  unfold coord amount radius
  rw [val_prod,val_int,read_times,a.base_eq]
  norm_num;module

theorem Pose.site_mem (a : Pose) (ok : a.safe) {z : Plane} :
    z ∈ a.realize.sites ↔ ∃ i ∈ tips, z=decode (a.atN i) := by
  simp only [Block.sites,mem_image,coded_tip]
  constructor
  · rintro ⟨_,⟨i,mi,rfl⟩,rfl⟩
    exact ⟨_,mi,a.place ok i⟩
  rintro ⟨i,mi,rfl⟩
  exact ⟨_,⟨_,mi,rfl⟩,a.place ok i⟩

theorem zero_key (a : Pose) : a.atN 0=a.anchor := by
  unfold Pose.atN
  cases a.frame <;> cases a.twist <;> simp [raw,Face.send,timesV,prod]

end Oct.Example
#print axioms Oct.Example.Pose.place
#print axioms Oct.Example.Pose.site_mem
