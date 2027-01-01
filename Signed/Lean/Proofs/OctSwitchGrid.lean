import OctBlockNames

/-! Exact lattice coordinates for the multiplicity switches. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Switch
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset
open scoped Classical
abbrev Grid := ℤ × ℤ
local notation "V" => (ℝ × ℝ)

def vector (i : Grid) : V := (i.1:ℝ) • Model.b + (i.2:ℝ) • Model.c
def pt (i : Grid) : Plane := ⟨vector i⟩
def rank (i : Grid) : ℤ := 2*i.1+i.2

theorem difference (i j : Grid) : vector (i-j) = vector i-vector j := by
  simp only [vector,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,sub_smul];abel

theorem distance (i j : Grid) : dist (pt i) (pt j) = N (vector (i-j)) := by
  rw [difference];rfl

theorem form_b (i : Grid) : q*(vector i).1+(vector i).2 = (i.1:ℝ)+i.2/2 := by
  simp [vector,Model.b,Model.c,q]
  linear_combination ((i.1:ℝ)/4-(i.2:ℝ)/4 : ℝ)*r_sq

theorem form_c (i : Grid) : -(vector i).1+q*(vector i).2 = (r-1/2)*i.2 := by
  simp [vector,Model.b,Model.c,q]
  linear_combination ((i.1:ℝ)/4 : ℝ)*r_sq

theorem pt_inj : Function.Injective pt := by
  intro i j eq
  have k : vector i = vector j := congrArg Plane.pt eq
  have w := form_c i
  have e := form_b i
  rw [k,form_c] at w
  have u := mul_left_cancel₀ (by linarith [r_lo] : r-1/2 ≠ 0) w
  rw [k,form_b,← u] at e
  exact Prod.ext (by exact_mod_cast (add_right_cancel e).symm) (by exact_mod_cast u.symm)

theorem close_grid (i : Grid) (small : N (vector i) ≤ 1) :
    -1 ≤ i.2 ∧ i.2 ≤ 1 ∧ -2 ≤ rank i ∧ rank i ≤ 2 := by
  have fb := form_b i
  have fc := form_c i
  have px := (N_major_x (vector i)).trans small
  have py := (N_major_y (vector i)).trans small
  have one := (abs_le.mp (show |q*(vector i).1+(vector i).2| ≤ 1 by
    apply (abs_add_le ..).trans;rw [abs_mul,abs_of_nonneg q_nn];exact py))
  have two := abs_le.mp (show |-(vector i).1+q*(vector i).2| ≤ 1 by
    apply (abs_add_le ..).trans;rw [abs_mul,abs_of_nonneg q_nn,abs_neg];exact px)
  rw [fb] at one
  rw [fc] at two
  have y : -2 < (i.2:ℝ) ∧ (i.2:ℝ) < 2 := by
    constructor
    · by_contra! k
      linarith [mul_le_mul_of_nonneg_left k (by linarith [r_lo] : 0 ≤ r-1/2),r_lo]
    by_contra! k
    linarith [mul_le_mul_of_nonneg_left k (by linarith [r_lo] : 0 ≤ r-1/2),r_lo]
  have v : -2 < i.2 ∧ i.2 < 2 := by exact_mod_cast y
  have w : (-2:ℝ) ≤ 2*(i.1:ℝ)+(i.2:ℝ) ∧ 2*(i.1:ℝ)+i.2 ≤ 2 := by constructor <;> linarith
  have l : -2 ≤ rank i ∧ rank i ≤ 2 := by unfold rank;exact_mod_cast w
  exact ⟨by omega,by omega,l⟩

theorem short_list (i : Grid) (small : N (vector i) ≤ 1) (nz : i ≠ 0) :
    i = (1,0) ∨ i = (-1,0) ∨ i = (0,1) ∨ i = (0,-1) ∨ i = (-1,1) ∨ i = (1,-1) := by
  obtain ⟨l,h,u,v⟩ := close_grid i small
  rcases i with ⟨x,y⟩
  have out : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! bad
    exact nz (Prod.ext bad.1 bad.2)
  change -1 ≤ y at l
  change y ≤ 1 at h
  change -2 ≤ 2*x+y at u
  change 2*x+y ≤ 2 at v
  simp only [Prod.mk.injEq]
  omega

theorem grid_spacing {i j : Grid} (ne : i ≠ j) : 1 ≤ dist (pt i) (pt j) := by
  rw [distance]
  by_contra! bad
  have one : N Model.b = 1 := by simpa [Plane.dist_def,Model.p₀,Model.p₁] using Model.d01
  have two : N Model.c = 1 := by simpa [Plane.dist_def,Model.p₀,Model.p₂] using Model.d02
  have three : N (Model.c-Model.b) = 1 := by
    rw [N_sub_comm];exact Model.d12
  have a := short_list _ bad.le (sub_ne_zero.mpr ne)
  rcases a with u|u|u|u|u|u <;>
    simp [u,vector,one,two,← sub_eq_add_neg,neg_add_eq_sub,three] at bad
  rw [N_sub_comm,three] at bad
  exact lt_irrefl _ bad

def turn : Block := ⟨0,1,one_pos,_,cw_move.comp flipX_move⟩
def shift (i : Grid) : Block := ⟨vector i,1,one_pos,id,.base⟩
def I (x y : ℤ) : Block := shift (x,y)
def J (x y : ℤ) : Block := (shift (x+1,y)).after (turn.after ⟨0,1,one_pos,_,neg_move⟩)
def T : Block := (shift (2,4)).after turn
def τ (i : Grid) : Grid := (i.1+i.2+2,4-i.2)

theorem turn_b : turn.orient Model.b = Model.b := by
  ext <;> simp [turn,cw,Model.b,u] <;> nlinarith only [r_sq]
theorem turn_c : turn.orient Model.c = Model.b-Model.c := by
  ext <;> simp [turn,cw,Model.b,Model.c,u] <;> nlinarith only [r_sq]

theorem move_pt (i : Grid) : T.place (pt i) = pt (τ i) := by
  rw [T,Block.compose]
  apply Plane.ext
  change vector (2,4) + (1:ℝ) • (id (0 + (1:ℝ) • turn.orient (vector i))) = vector (τ i)
  simp only [vector,τ,id_eq,one_smul,zero_add,turn.symmetry.add_eq,turn.symmetry.scalar,
    turn_b,turn_c,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  module

theorem rank_step (i : Grid) : rank (τ i) = rank i + 8 := by simp only [rank,τ];ring

end Oct.Switch

#print axioms Oct.Switch.grid_spacing
#print axioms Oct.Switch.move_pt
