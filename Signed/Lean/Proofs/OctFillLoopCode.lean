import OctFillPair
import OctExampleModel

/-! Exact certificate language for a chain of unit blocks. Coordinates
are recorded as (a+b√2)/16 in each component. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}


namespace Loop
open Oct.Example
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

def point16 (v : Pair) : Plane := ⟨(1/16:ℝ) • readV v⟩

def turn2 (p : Pair) : Pair :=
  (prod (0,1) (p.1+p.2),prod (0,1) (p.2-p.1))

def cycle (n : ℕ) (v : Pair) : Pair :=
  match n with
  | 0 => v
  | 1 => turn2 v
  | 2 => (v.2,-v.1)
  | 3 => turn2 (v.2,-v.1)
  | 4 => -v
  | 5 => -turn2 v
  | 6 => -(v.2,-v.1)
  | _ => -turn2 (v.2,-v.1)

theorem turn2_eq (v : Pair) : readV (turn2 v) = (2:ℝ) • cw (readV v) := by
  have eq : Example.val (0,1)=r := by simp [Example.val]
  ext <;> simp [readV,turn2,val_prod,val_add,val_sub,cw,u,eq] <;> ring

def twisted (e : Bool) (v : Pair) : Pair := if e then (-v.2,-v.1) else v

theorem twisted_ok (e : Bool) (v : Pair) : readV (twisted e v) = reflect e (readV v) := by
  cases e <;> simp [twisted,reflect,mirror,readV,val_neg]

def factor (i : ℕ) : ℝ := if i%2=0 then 1 else 2

theorem cycle_ok {i : ℕ} (hi : i<8) (v : Pair) : readV (cycle i v)=factor i • spin i (readV v) := by
  have q2 (p : Pair) : readV (p.2,-p.1) = spin 2 (readV p) := by rw [spin_two];simp [readV,val_neg]
  have th (p : Pair) : readV (turn2 (p.2,-p.1)) = (2:ℝ) • spin 3 (readV p) := by
    rw [turn2_eq,q2];rfl
  have first (k : ℕ) (h : k<4) : readV (cycle k v)=factor k • spin k (readV v) := by
    interval_cases k
    · simp [cycle,factor,spin]
    · exact turn2_eq v
    · simpa [cycle,factor] using q2 v
    exact th v
  by_cases low : i<4
  · exact first i low
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
  have small : j<4 := by omega
  have e : cycle (4+j) v = -cycle j v := by interval_cases j <;> rfl
  have e' : factor (4+j)=factor j := by interval_cases j <;> rfl
  rw [e,e',read_neg,first j small,spin_sum,spin_four,smul_neg]

structure Tile where
  base : Pair
  face : ℕ
  hand : Bool

def Tile.block (a : Tile) : Block :=
  ⟨(point16 a.base).pt,1,one_pos,_,(spin_move a.face).comp (show Move (reflect a.hand) from by
    cases a.hand;exact .base;exact mirror_move)⟩


def Tile.point (a : Tile) (i : ℕ) :=
  let c := cycle a.face (twisted a.hand (raw i))
  a.base + if a.face%2=0 then c+c else c

theorem Tile.point_ok (a : Tile) (lt : a.face<8) (i : ℕ) :
    a.block.place (fid i) = point16 (a.point i) := by
  apply Plane.ext
  simp only [Block.place,Tile.block,Tile.point,point16,one_smul,read_add,smul_add]
  split
  next even => rw [read_add,cycle_ok lt,twisted_ok,raw_eq,factor,ite_eq_left even,
    (show Move (reflect a.hand) from by cases a.hand;exact .base;exact mirror_move).scalar,
    (spin_move _).scalar];module
  next odd => rw [cycle_ok lt,twisted_ok,raw_eq,factor,ite_eq_right odd,
    (show Move (reflect a.hand) from by cases a.hand;exact .base;exact mirror_move).scalar,
    (spin_move _).scalar];module

def Tile.marks (a : Tile) := tips.map a.point

theorem Tile.mark_ok (a : Tile) (lt : a.face<8) (x : Plane) :
    x∈a.block.sites ↔ ∃ v∈a.marks, x=point16 v := by
  simp only [Tile.marks,List.mem_map,Block.sites,mem_image,coded_tip]
  constructor
  · rintro ⟨_,⟨i,m,rfl⟩,rfl⟩
    exact ⟨_,⟨i,m,rfl⟩,a.point_ok lt i⟩
  rintro ⟨_,⟨i,m,rfl⟩,rfl⟩
  exact ⟨_,⟨i,m,rfl⟩,a.point_ok lt i⟩


theorem gap16 (v w : Pair) : dist (point16 v) (point16 w) = (1/16:ℝ) * N (readV (v-w)) := by
  rw [Plane.dist_def]
  change N ((1/16:ℝ) • readV v - (1/16:ℝ) • readV w) = _
  rw [← smul_sub,← read_sub,N_smul,abs_of_pos (by norm_num)]

def bad (p : Pair) := between (sint 1) (-(timesV (sint 1000) p).2) ||
  between (sint 1) (-(timesV (sint 1000) p).1-(timesV (sint 1000) p).2)

theorem bad_ok {v : Pair} (h : bad v) :
    (readV v).2<0 ∨ (readV v).1+(readV v).2<0 := by
  simp only [bad,Bool.or_eq_true] at h
  rcases h with h|h
  · left
    have e := between_sound h
    rw [val_int,val_neg,show Example.val (timesV (sint 1000) v).2 =
      (readV (timesV (sint 1000) v)).2 from rfl,read_times,val_int,Prod.smul_snd,smul_eq_mul] at e
    norm_num at e;linarith
  right
  have e := between_sound h
  rw [val_int,val_sub,val_neg,show Example.val (timesV (sint 1000) v).2 =
      (readV (timesV (sint 1000) v)).2 from rfl,show Example.val (timesV (sint 1000) v).1 =
      (readV (timesV (sint 1000) v)).1 from rfl,read_times,val_int,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul] at e
  norm_num at e;linarith

theorem necessary {v : V} (t : Triple v) : 0≤v.2 ∧ 0 ≤ v.1+v.2 := by
  by_contra! fail
  have a1 := N_major_x v
  have a2 := N_major_y v
  have test := mul_le_mul_of_nonneg_left (neg_le_abs v.1) q_nn
  have test' := mul_le_mul_of_nonneg_left (le_abs_self v.1) q_nn
  have top := mul_le_mul_of_nonneg_left (le_abs_self v.2) q_nn
  have low := mul_le_mul_of_nonneg_left (neg_le_abs v.2) q_nn
  have s1 := le_abs_self v.1
  have s2 := neg_le_abs v.1
  have b1 := le_abs_self v.2
  have b2 := neg_le_abs v.2
  by_cases h : v.2 < 0
  · rcases t with t|t|t <;> linarith only [a1,a2,h,test,test',low,b2,s1,t,mul_neg_of_pos_of_neg q_pos h]
  have j := fail (le_of_not_gt h)
  have l := mul_lt_mul_of_pos_left j q_pos
  have c := mul_nonneg (sub_nonneg.mpr q_lt.le) (le_of_not_gt h)
  have low2 := mul_neg_of_pos_of_neg (sub_pos.mpr q_lt) j
  rcases t with t|t|t <;> linarith only [a1,a2,j,l,c,t,test,s2,b1,top,low2,b2,s1,le_of_not_gt h,mul_nonneg q_nn (le_of_not_gt h)]
end Loop
end Oct.Fill
#print axioms Oct.Fill.Loop.necessary
