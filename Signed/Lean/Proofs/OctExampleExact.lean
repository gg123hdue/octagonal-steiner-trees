import OctExampleTube
import OctLocalCap

/-! Integer pairs mean a+b√2. The kernel checks lower bounds using
an enclosing rational interval. All constants here are exact. -/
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

def err : ℝ := 1/10000
theorem err_pos : 0<err := by norm_num [err]

abbrev Alg := ℤ × ℤ
abbrev Pair := Alg × Alg

def side (v : Alg) : Bool :=
  decide (1000000 * v.1 + (if 0≤v.2 then 1414213 else 1414214) * v.2 ≥ 0)

def val (v : Alg) : ℝ := (v.1 : ℝ)+v.2*r
def prod (v w : Alg) : Alg :=
  (v.1*w.1+2*v.2*w.2,v.2*w.1+v.1*w.2)

def readV (x : Pair) : V := (val x.1,val x.2)
def timesV (t : Alg) (v : Pair) : Pair := (prod t v.1,prod t v.2)
def sint (n : ℤ) : Alg := (n,0)

theorem val_add (v w : Alg) : val (v+w)=val v+val w := by simp [val];ring
theorem val_sub (v w : Alg) : val (v-w)=val v-val w := by simp [val];ring
theorem val_neg (v : Alg) : val (-v)= -val v := by simp [val];ring
theorem val_prod (v w : Alg) : val (prod v w)=val v*val w := by
  simp [val,prod]
  linear_combination -(v.2:ℝ)*w.2*r_sq
@[simp] theorem val_int (n : ℤ) : val (sint n)=(n:ℝ) := by simp [val,sint]
theorem read_add (v w : Pair) : readV (v+w)=readV v+readV w := by simp [readV,val_add]
theorem read_sub (v w : Pair) : readV (v-w)=readV v-readV w := by simp [readV,val_sub]
theorem read_neg (v : Pair) : readV (-v)= -readV v := by simp [readV,val_neg]
theorem read_times (n : Alg) (x : Pair) : readV (timesV n x)=val n • readV x := by
  simp [readV,timesV,val_prod]

theorem side_sound {v : Alg} (h : side v) : 0 ≤ val v := by
  unfold side at h
  rw [decide_eq_true_eq] at h
  unfold val
  split at h
  next h0 =>
    have test : (0:ℝ) ≤ 1000000*(v.1:ℝ)+1414213*(v.2:ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left LocalBound.rL.le (show (0:ℝ) ≤ v.2 by exact_mod_cast h0)]
  next h0 =>
    have test : (0:ℝ) ≤ 1000000*(v.1:ℝ)+1414214*(v.2:ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonpos_left LocalBound.rH.le (show (v.2:ℝ) ≤ 0 by exact_mod_cast (lt_of_not_ge h0).le)]

def between (x y : Alg) : Bool := side (y-x)
theorem between_sound {x y : Alg} (h : between x y) : val x ≤ val y := by
  have e := side_sound h
  rw [val_sub] at e;exact sub_nonneg.mp e

def supp (v : Pair) : List Alg :=
  let q' : Alg := (-1,1)
  let x := v.1
  let y := v.2
  let qx := prod q' x
  let qy := prod q' y
  [x+qy,-x-qy,x-qy,qy-x,qx+y,-qx-y,qx-y,y-qx]

theorem supp_sound (v : Pair) (i : Alg) (h : i ∈ supp v) : val i ≤ N (readV v) := by
  have h1 := N_major_x (readV v)
  have h2 := N_major_y (readV v)
  have zz := mul_le_mul_of_nonneg_left (le_abs_self (val v.2)) q_nn
  have z0 := mul_le_mul_of_nonneg_left (neg_le_abs (val v.2)) q_nn
  have pp := mul_le_mul_of_nonneg_left (le_abs_self (val v.1)) q_nn
  have p0 := mul_le_mul_of_nonneg_left (neg_le_abs (val v.1)) q_nn
  simp only [readV] at h1 h2 ⊢
  have c : val (-1,1)=q := by simp [val,q];ring
  simp only [supp,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [val_neg,val_add,val_sub,val_prod,c] <;>
    linarith only [h1,h2,pp,p0,zz,z0,le_abs_self (val v.1),le_abs_self (val v.2),
      neg_le_abs (val v.1),neg_le_abs (val v.2)]

def above (x : Alg) (v : Pair) := (supp v).any (between x)
def below (v : Pair) (x : Alg) := (supp v).all (fun y => between y x)

theorem above_sound {v : Pair} {x : Alg} (h : above x v) : val x ≤ N (readV v) := by
  obtain ⟨i,mi,e⟩ := List.any_eq_true.mp h
  exact (between_sound e).trans (supp_sound _ _ mi)

theorem below_sound {v : Pair} {x : Alg} (h : below v x) : N (readV v) ≤ val x := by
  have direct (i : Alg) (m : i ∈ supp v) : val i ≤ val x :=
    between_sound (List.all_eq_true.mp h _ m)
  have c : val (-1,1)=q := by simp [val,q];ring
  simp only [supp,List.mem_cons,List.not_mem_nil,or_false] at direct
  have e1 := direct _ (.inl rfl)
  have e2 := direct _ (.inr (.inl rfl))
  have e3 := direct _ (.inr (.inr (.inl rfl)))
  have e4 := direct _ (.inr (.inr (.inr (.inl rfl))))
  have e5 := direct _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have e6 := direct _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have e7 := direct _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have e8 := direct _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  simp only [val_neg,val_add,val_sub,val_prod,c] at e1 e2 e3 e4 e5 e6 e7 e8
  apply LocalBound.four.mpr
  constructor <;> simp only [readV] <;> rw [abs_le] <;> constructor <;>
    linarith only [e1,e2,e3,e4,e5,e6,e7,e8]

/-- Each physical scale is 16 times the common weight of its coded unit. -/
def mag : ℤ := 840*82
def unit : ℝ := err/(16*(mag:ℝ))
def price : Alg := (16*mag,0)

theorem unit_pos : 0 < unit := by norm_num [unit,mag,err]
theorem rate : unit * val price = err := by norm_num [val,price,unit,mag,err]

def coord (v : Pair) : V := unit • readV v
def decode (v : Pair) : Plane := ⟨coord v⟩
def amount (x : Alg) : ℝ := unit*val x

theorem coord_sub (v w : Pair) : coord (v-w)=coord v-coord w := by
  rw [coord,read_sub,smul_sub];rfl
theorem coord_add (v w : Pair) : coord (v+w)=coord v+coord w := by
  rw [coord,read_add,smul_add];rfl
theorem gap (v w : Pair) : dist (decode v) (decode w)=unit*N (readV (v-w)) := by
  rw [Plane.dist_def]
  change N (coord v-coord w)=_
  rw [← coord_sub,coord,N_smul,abs_of_pos unit_pos]

end Oct.Example
#print axioms Oct.Example.below_sound
