import OctFineRound
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof.Fine
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


def stop (x y : ℝ) (i j : ℤ) (a : ℝ) : Prop :=
  a ∈ Set.Icc (0:ℝ) 1 ∧ (∀ t ∈ Set.Icc (0:ℝ) a, |x+t*(y-x)-i| ≤ 1/2) ∧
  (i=j → a=1) ∧ (i≠j → ∃ k : ℤ, (k=i+1 ∨ i=k+1) ∧
    |x+a*(y-x)-k| ≤ 1/2 ∧ |(k:ℝ)-j|+1=|(i:ℝ)-j|)

theorem exit_right {x y : ℝ} {i j : ℤ} (sx : |x-(i:ℝ)| ≤ 1/2)
    (sy : |y-(j:ℝ)| ≤ 1/2) (ord : i < j) : ∃ a, stop x y i j a := by
  have step : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1≤j by omega)
  rw [abs_le] at sx sy
  have d : 0 ≤ y-x := by linarith
  let f : ℝ → ℝ := fun t => x+t*(y-x)
  obtain ⟨a,ha,hx⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    (show ContinuousOn f (Set.Icc 0 1) from by unfold f;fun_prop)
    (show (i:ℝ)+1/2 ∈ Set.Icc (f 0) (f 1) by unfold f;constructor <;> linarith)
  change x+a*(y-x)=(i:ℝ)+1/2 at hx
  refine ⟨a,ha,?_,fun bad => False.elim (ord.ne bad),?_⟩
  · rintro t ⟨h,k⟩
    rw [abs_le]
    constructor <;> linarith only [sx,hx,mul_nonneg h d,mul_le_mul_of_nonneg_right k d]
  intro _
  refine ⟨i+1,.inl rfl,?_,?_⟩
  · rw [Int.cast_add,Int.cast_one,hx,abs_le];constructor <;> linarith
  rw [Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
  ring

theorem exit_axis {x y : ℝ} {i j : ℤ} (sx : |x-(i:ℝ)| ≤ 1/2)
    (sy : |y-(j:ℝ)| ≤ 1/2) : ∃ a, stop x y i j a := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact exit_right sx sy lt
  · subst j
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_,fun _ => rfl,fun h => False.elim (h rfl)⟩
    rintro t ⟨lo,hi⟩
    rw [abs_le] at sx sy ⊢
    constructor
    · linarith only [mul_le_mul_of_nonneg_left sx.1 (sub_nonneg.mpr hi),
        mul_le_mul_of_nonneg_left sy.1 lo]
    linarith only [mul_le_mul_of_nonneg_left sx.2 (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left sy.2 lo]
  have neg {a : ℝ} {n : ℤ} (h : |a-(n:ℝ)| ≤ 1/2) : |-a-((-n:ℤ):ℝ)| ≤ 1/2 := by
    rw [Int.cast_neg,neg_sub_neg,abs_sub_comm];exact h
  obtain ⟨a,ha,hx,_,step⟩ := exit_right (neg sx) (neg sy) (by omega)
  refine ⟨a,ha,?_,fun bad => False.elim (gt.ne bad.symm),?_⟩
  · intro t ht
    have b := hx t ht
    rw [Int.cast_neg,abs_le] at b
    rw [abs_le]
    constructor <;> linarith
  intro _
  obtain ⟨k,hk,c,d⟩ := step (by omega)
  refine ⟨-k,by omega,?_,?_⟩
  · rw [abs_le] at c
    rw [Int.cast_neg,abs_le]
    constructor <;> linarith
  simp only [Int.cast_neg,neg_sub_neg,abs_sub_comm (j:ℝ) (i:ℝ)] at d
  rw [Int.cast_neg,show -(k:ℝ)-j= -((k:ℝ) - -j) by ring,abs_neg];exact d

end Oct.GridProof.Fine
