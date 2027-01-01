import OctFillRadial

/-! When a common source touches several marks of a leaf, the extra
distances constrain the signs of the supporting projections. -/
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

private theorem advance {v w : V} (south : v.2<0) (he : 0<k)
    (up : 0<w.2)
    (base : q* |w.1| <w.2) (left : v.1<0 → |v.2| < |v.1| → 0 < w.1+q*w.2)
    (right : 0≤v.1 → |v.2| < |v.1| → w.1<q*w.2) : N v<N (v-k • w) := by
  have slack : |v.1|-k* |w.1| ≤ |v.1-k*w.1| := by
    have e := abs_add_le (v.1-k*w.1) (k*w.1)
    rw [sub_add_cancel,abs_mul,abs_of_pos he] at e
    linarith
  have drift : |v.2-k*w.2| = |v.2|+k*w.2 := by
    rw [abs_of_neg south,abs_of_neg (sub_neg.mpr (south.trans (mul_pos he up)))];ring
  rw [N_as_max,N_as_max,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,drift]
  have second : q* |v.1| + |v.2| < q* |v.1-k*w.1|+(|v.2|+k*w.2) := by
    linarith only [mul_le_mul_of_nonneg_left slack q_nn,mul_lt_mul_of_pos_left base he]
  rcases le_or_gt |v.1| |v.2| with low|big
  · rw [max_eq_right (by linarith only [mul_nonneg (sub_nonneg.mpr q_lt.le) (sub_nonneg.mpr low)] :
      |v.1|+q* |v.2| ≤q* |v.1| + |v.2|)]
    exact second.trans_le (le_max_right ..)
  apply max_lt _ (second.trans_le (le_max_right ..))
  apply lt_of_lt_of_le _ (le_max_left ..)
  rcases lt_or_ge v.1 0 with drop|rise
  · rw [abs_of_neg drop]
    linarith only [neg_le_abs (v.1-k*w.1),mul_pos he (left drop big)]
  rw [abs_of_nonneg rise]
  linarith only [le_abs_self (v.1-k*w.1),mul_lt_mul_of_pos_left (right rise big) he]

private theorem orient_sign {i : Plane} (mi : i∈Model.six) (ni : i≠p₀) :
    0 < i.pt.2 ∧ q* |i.pt.1| < i.pt.2 ∧
    (0 < i.pt.1+q*i.pt.2 ∨ i=p₂ ∨ i=p₄) ∧
    (i.pt.1 < q*i.pt.2 ∨ i=p₁) := by
  simp only [Model.six,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (ni rfl).elim
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    all_goals
      first | (right;right;rfl) | (right;left;rfl) | (right;rfl) |
        (try left
         simp [p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,q] <;>
         first | linarith only [r_lo,r_hi,r_sq] | (rw [abs_of_nonpos (by linarith only [r_lo,r_hi])] ;linarith only [r_lo,r_hi,r_sq]) |
           (rw [abs_of_nonneg (by linarith only [r_lo,r_hi])] ;linarith only [r_lo,r_hi,r_sq]))

private theorem tilt {d w : V} (west : d.1≤d.2) (south : (d+l • w).2 < 0) (cash : 0<l)
    (up : 0<w.2) (less : |w.1|<w.2) (arm : 0<w.1+q*w.2) :
    N (d+l • w) < N d := by
  have lean : (d+l • w).1<0 := by
    have oy : d.2+l*w.2<0 := by simpa using south
    simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linarith only [oy,west,mul_lt_mul_of_pos_left (abs_lt.mp less).2 cash]
  have rail : 0 < q*w.1 + w.2 := by
    linarith only [mul_lt_mul_of_pos_left (abs_lt.mp less).1 q_pos,
       mul_pos (sub_pos.mpr q_lt) up]
  rw [N_as_max (d+l • w),abs_of_neg south,abs_of_neg lean]
  have one := N_major_x d
  have two := N_major_y d
  have h := mul_le_mul_of_nonneg_left (neg_le_abs d.1) q_nn
  have m := mul_le_mul_of_nonneg_left (neg_le_abs d.2) q_nn
  apply max_lt <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    linarith only [one,two,h,m,neg_le_abs d.1,neg_le_abs d.2,mul_pos cash arm,mul_pos cash rail]

theorem shared_gain {i : Plane} {v : V} (charge : 0<l) (south : (v+l • (p₅.pt-i.pt)).2 < 0)
    (compete : N v = N (v+l • (p₅.pt-i.pt))) (atI : i∈Model.six) (off : i≠p₀)
    (move : 0 < k) : N v < N (v - k • i.pt) := by
  obtain ⟨tall,side,left,right⟩ := orient_sign atI off
  have high : 0 ≤ (p₅.pt-i.pt).2 := (model_wide atI).1
  have down : v.2<0 := by
    change v.2 + l*(p₅.pt-i.pt).2 < 0 at south
    linarith only [south,mul_nonneg charge.le high]
  apply advance down move tall side
  · intro west big
    rw [abs_of_neg down,abs_of_neg west] at big
    rcases left with done|rfl|rfl
    · exact done
    all_goals
      have dead := tilt (by linarith only [big] : v.1≤v.2) south charge
      exact False.elim (compete.not_gt (dead (by simp [p₅,p₄,p₂,Model.c,Model.b];linarith [r_lo])
        (by rw [abs_lt];simp [p₅,p₄,p₂,Model.c,Model.b];first | (constructor <;> linarith [r_lo,r_hi]) | linarith [r_lo,r_hi])
        (by simp [p₅,p₄,p₂,Model.c,Model.b,q];linarith [r_lo,r_hi,r_sq])))
  intro east big
  rw [abs_of_neg down,abs_of_nonneg east] at big
  rcases right with done|rfl
  · exact done
  let G (v : V) := (-v.1,v.2)
  have act : Move G := flipX_move
  rw [← act.norm v,← act.norm (v+l • (p₅.pt-p₁.pt)),act.add_eq,act.scalar] at compete
  refine (compete.not_gt (tilt (show (G v).1 ≤ (G v).2 from by change -v.1 ≤ v.2;linarith only [big])
      (w:=G (p₅.pt-p₁.pt)) ?_ charge ?_ ?_ ?_)).elim
  · change (G v).2 + l*(G (p₅.pt-p₁.pt)).2 < 0
    exact south
  all_goals simp [G,p₅,p₁,Model.c,Model.b,q]
  all_goals first | (rw [abs_lt];constructor <;> linarith only [r_lo,r_hi,r_sq]) |
    linarith only [r_lo,r_hi,r_sq]

end Oct.Fill
#print axioms Oct.Fill.shared_gain
