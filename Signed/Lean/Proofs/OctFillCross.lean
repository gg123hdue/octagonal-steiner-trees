import OctFillCorners
import OctLatticeDegreeContact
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


private theorem small_sub (w : V) (h : |w.1| ≤ 3/4) (k : |w.2| ≤ 1/4) : N w < 1 := by
  rw [N_as_max,max_lt_iff]
  constructor <;> linarith only [h,k,mul_le_mul_of_nonneg_left h q_nn,
    mul_le_mul_of_nonneg_left k q_nn,show q<1/2 from by unfold q;linarith [r_hi]]

theorem crossed (h : Move F) (lo : 1 ≤ N (Model.c-F Model.c)) (hi : 1 ≤ N (Model.c+F Model.c)) :
    (1+r)/4 ≤ |(F Model.c).1| := by
  obtain ⟨j,e,lt,pose⟩ := h.frame
  have cases (i : ℕ) (hi : i<4) :
      (1+r)/4 ≤ |(spin i (reflect e Model.c)).1| ∨
      (|(Model.c-spin i (reflect e Model.c)).1| ≤ 3/4 ∧
       |(Model.c-spin i (reflect e Model.c)).2| ≤ 1/4) ∨
      (|(Model.c+spin i (reflect e Model.c)).1| ≤ 3/4 ∧
       |(Model.c+spin i (reflect e Model.c)).2| ≤ 1/4) := by
    have fix : r*r^2=2*r := by rw [r_sq,mul_comm]
    have fourth : r^4=4 := by rw [show 4=2*2 by rfl,pow_mul,r_sq];norm_num
    interval_cases i <;> cases e <;>
      simp only [spin,reflect,mirror,cw,Model.c,u,Bool.false_eq_true,ite_true,ite_false,
        le_abs,abs_le,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;>
      first
        | (left;left;linarith only [r_lo,r_hi,r_sq,fix,fourth])
        | (left;right;linarith only [r_lo,r_hi,r_sq,fix,fourth])
        | (right;left;constructor <;> constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth])
  rw [pose] at lo hi ⊢
  by_cases lim : j<4
  · rcases cases j lim with ok|⟨h,k⟩|⟨h,k⟩
    · exact ok
    · exact False.elim ((small_sub _ h k).not_ge lo)
    exact False.elim ((small_sub _ h k).not_ge hi)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lim)
  rw [spin_sum,spin_four,Prod.fst_neg,abs_neg] at ⊢
  rw [spin_sum,spin_four,sub_neg_eq_add] at lo
  rw [spin_sum,spin_four,← sub_eq_add_neg] at hi
  rcases cases i (by omega) with ok|⟨h,k⟩|⟨h,k⟩
  · exact ok
  · exact False.elim ((small_sub _ h k).not_ge hi)
  exact False.elim ((small_sub _ h k).not_ge lo)

theorem cross_axis (hf : Move F) (hc : (F Model.c).1 < 0) (hb : 0 < (F Model.b).1) :
    ∀ x : V, (F x).1=x.1 := by
  obtain ⟨j,e,lt,pose⟩ := hf.frame
  rw [pose] at hc hb
  have fix : r*r^2=2*r := by rw [r_sq,mul_comm]
  have fourth : r^4=4 := by rw [show 4=2*2 by rfl,pow_mul,r_sq];norm_num
  have raw (i : ℕ) (hi : i<4) :
      ((spin i (reflect e Model.c)).1 < 0 → 0 < (spin i (reflect e Model.b)).1 →
        ∀ x : V, (spin i (reflect e x)).1=x.1) ∧
      (0 < (spin i (reflect e Model.c)).1 → (spin i (reflect e Model.b)).1 < 0 →
        ∀ x : V, -(spin i (reflect e x)).1=x.1) := by
    interval_cases i <;> cases e <;> constructor <;> intro c b v <;>
      simp only [spin,reflect,mirror,cw,Model.c,Model.b,u,Bool.false_eq_true,ite_true,ite_false] at * <;>
      first | rfl | (linear_combination v.1/2*r_sq) | linarith only [r_lo,r_hi,r_sq,fix,fourth,c,b]
  by_cases lim : j<4
  · intro x;rw [pose];exact (raw j lim).1 hc hb x
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lim)
  rw [spin_sum,spin_four,Prod.fst_neg] at hc hb
  intro x
  rw [pose,spin_sum,spin_four,Prod.fst_neg]
  exact (raw i (by omega)).2 (neg_neg_iff_pos.mp hc) (neg_pos.mp hb) x

end Oct.Fill
#print axioms Oct.Fill.crossed
#print axioms Oct.Fill.cross_axis
