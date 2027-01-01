import OctSoloRows

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def see (n : ℕ) (v : V) := val (normal n).1*v.1 + val (normal n).2*v.2
variable {n : ℕ} {x y : V}

theorem see_sub (n : ℕ) (x y : V) : see n (x-y) = see n x - see n y := by
  simp only [see,Prod.fst_sub,Prod.snd_sub]
  ring

theorem see_upper (n : ℕ) (hn : n<16) (v : V) : see n v ≤ 2*N v := by
  have hx := N_major_x v
  have hy := N_major_y v
  have A := mul_le_mul_of_nonneg_left (le_abs_self v.1) q_nn
  have B := mul_le_mul_of_nonneg_left (neg_le_abs v.1) q_nn
  have C := mul_le_mul_of_nonneg_left (le_abs_self v.2) q_nn
  have D := mul_le_mul_of_nonneg_left (neg_le_abs v.2) q_nn
  unfold q at hx hy A B C D
  interval_cases n <;> norm_num [see,normal,val] <;>
    linarith only [hx,hy,A,B,C,D,le_abs_self v.1,le_abs_self v.2,neg_le_abs v.1,neg_le_abs v.2]

theorem maximal (v : V) (j : ℕ) : ∃ n ∈ init (.far j), 2*N v ≤ see n v := by
  by_cases hi : |v.2| ≤ |v.1|
  · by_cases hx : 0 ≤ v.1 <;> by_cases hy : 0 ≤ v.2
    · refine ⟨0,by simp [init],?_⟩
      rw [N,max_eq_left hi,min_eq_right hi,abs_of_nonneg hx,abs_of_nonneg hy]
      norm_num [see,normal,val,q]
      linarith
    · refine ⟨2,by simp [init],?_⟩
      rw [N,max_eq_left hi,min_eq_right hi,abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy)]
      norm_num [see,normal,val,q]
      linarith
    · refine ⟨4,by simp [init],?_⟩
      rw [N,max_eq_left hi,min_eq_right hi,abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy]
      norm_num [see,normal,val,q]
      linarith
    · refine ⟨6,by simp [init],?_⟩
      rw [N,max_eq_left hi,min_eq_right hi,abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy)]
      norm_num [see,normal,val,q]
      linarith
  · have lo := le_of_not_ge hi
    by_cases hx : 0 ≤ v.1 <;> by_cases hy : 0 ≤ v.2
    · refine ⟨1,by simp [init],?_⟩
      rw [N,max_eq_right lo,min_eq_left lo,abs_of_nonneg hx,abs_of_nonneg hy]
      norm_num [see,normal,val,q]
      linarith
    · refine ⟨3,by simp [init],?_⟩
      rw [N,max_eq_right lo,min_eq_left lo,abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy)]
      norm_num [see,normal,val,q]
      linarith
    · refine ⟨5,by simp [init],?_⟩
      rw [N,max_eq_right lo,min_eq_left lo,abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy]
      norm_num [see,normal,val,q]
      linarith
    · refine ⟨7,by simp [init],?_⟩
      rw [N,max_eq_right lo,min_eq_left lo,abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy)]
      norm_num [see,normal,val,q]
      linarith

theorem read_projection (g i : ℕ) (b : Bool) (j n : ℕ) :
    val (projection g i b j n) = see n (readV (cardPt g i b j)) := by
  simp only [projection,scalar,readV,see,val_add,val_prod]
  ring

end Oct.One
#print axioms Oct.One.see_upper
#print axioms Oct.One.maximal
