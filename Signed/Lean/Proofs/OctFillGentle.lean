import OctFillTest

/-! An acute-to-acute junction turns the block axis by at most one compass step. -/
set_option linter.unusedSimpArgs false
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



namespace Bend

def Gentle (F : V → V) :=
  ∀ v : V, (F v).2=v.2 ∨ (F v).2=u*(v.2-v.1) ∨ (F v).2=u*(v.2+v.1)

private theorem clash (w : V) (h : |w.1| ≤ 3/5) (g : |w.2| ≤ 3/5) : N w < 1 := by
  rw [N_as_max,max_lt_iff]
  constructor <;> linarith only [h,g,mul_le_mul_of_nonneg_left h q_nn,
    mul_le_mul_of_nonneg_left g q_nn,show q<1/2 from by unfold q;linarith [r_hi]]

def Arm (v : V) := v=Model.b ∨ v=Model.c

theorem gentle_of_gap (hf : Move F)
    (gap : ∀ v, Arm v → ∀ w, Arm w → 1 ≤ N (v + F w)) : Gentle F := by
  obtain ⟨j,e,lt,pose⟩ := hf.frame
  have test (i : ℕ) (hi : i<4) (neg : Bool) :
      Gentle (fun v => if neg then -spin i (reflect e v) else spin i (reflect e v)) ∨
      ∃ v, Arm v ∧ ∃ w, Arm w ∧
        N (v + (if neg then -spin i (reflect e w) else spin i (reflect e w))) < 1 := by
    have fix : r*r^2=2*r := by rw [r_sq,mul_comm]
    have fourth : r^4=4 := by rw [show 4=2*2 by rfl,pow_mul,r_sq];norm_num
    interval_cases i <;> cases e <;> cases neg <;>
      simp only [Bool.false_eq_true,ite_true,ite_false]
    · left;intro v
      left
      simp only [spin,reflect,mirror,cw,u,Bool.false_eq_true,ite_true,ite_false,Prod.snd_neg]
    · right;refine ⟨Model.b,.inl rfl,Model.b,.inl rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · right;refine ⟨Model.b,.inl rfl,Model.b,.inl rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · right;refine ⟨Model.c,.inr rfl,Model.c,.inr rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · left;intro v
      right;left
      simp only [spin,reflect,mirror,cw,u,Bool.false_eq_true,ite_true,ite_false,Prod.snd_neg]
    · right;refine ⟨Model.b,.inl rfl,Model.c,.inr rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · left;intro v
      right;left
      simp only [spin,reflect,mirror,cw,u,Bool.false_eq_true,ite_true,ite_false,Prod.snd_neg]
      ring
    · right;refine ⟨Model.c,.inr rfl,Model.b,.inl rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · right;refine ⟨Model.c,.inr rfl,Model.b,.inl rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · right;refine ⟨Model.b,.inl rfl,Model.c,.inr rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · left;intro v
      left
      simp only [spin,reflect,mirror,cw,u,Bool.false_eq_true,ite_true,ite_false,Prod.snd_neg]
      linear_combination v.2/2*r_sq
    · right;refine ⟨Model.c,.inr rfl,Model.b,.inl rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · right;refine ⟨Model.c,.inr rfl,Model.b,.inl rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
    · left;intro v
      right;right
      simp only [spin,reflect,mirror,cw,u,Bool.false_eq_true,ite_true,ite_false,Prod.snd_neg]
      linear_combination (r*(v.2+v.1)/4)*r_sq
    · left;intro v
      right;right
      simp only [spin,reflect,mirror,cw,u,Bool.false_eq_true,ite_true,ite_false,Prod.snd_neg]
      linear_combination (r*(v.2+v.1)/4)*r_sq
    · right;refine ⟨Model.b,.inl rfl,Model.b,.inl rfl,?_⟩
      apply clash <;> simp only [spin,reflect,mirror,cw,Model.b,Model.c,u,Bool.false_eq_true,
        ite_true,ite_false,abs_le,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] <;>
        constructor <;> linarith only [r_lo,r_hi,r_sq,fix,fourth]
  have reduce (i : ℕ) (hi : i<4) (neg : Bool)
      (eq : ∀ v, F v = if neg then -spin i (reflect e v) else spin i (reflect e v)) :
      Gentle F := by
    rcases test i hi neg with good|⟨v,hv,w,hw,low⟩
    · rw [funext eq];exact good
    exact (low.not_ge (by rw [← eq];exact gap _ hv _ hw)).elim
  by_cases lim : j<4
  · exact reduce j lim false pose
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lim)
  exact reduce i (by omega) true (fun v => by rw [pose,spin_sum,spin_four];rfl)

end Bend
end Oct.Fill
#print axioms Oct.Fill.Bend.gentle_of_gap
