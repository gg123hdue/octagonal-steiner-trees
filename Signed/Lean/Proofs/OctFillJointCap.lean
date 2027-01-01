import OctFillAcuteChain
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

private theorem below {X Y R A B : ℝ}
    (X0 : 0≤X) (Y0 : 0<Y) (sx : X+q*Y ≤ R) (sy : q*X+Y ≤ R)
    (px : 0<A) (py : 0<B) (tx : A+q*B ≤ R) (ty : q*A+B ≤ R)
    (tx' : q*B ≤ A) (ty' : q*R-q*A+B-Y<R) (slope : q*A < B) (last : q*R-q*B+A<R) :
    N (X-A,Y-B) < R := by
  have small : X<R := by linarith only [sx,mul_pos q_pos Y0]
  rw [N_as_max,max_lt_iff]
  have xn := mul_nonneg q_nn X0
  have qy := mul_pos q_pos Y0
  have qt := mul_pos q_pos px
  have qp := mul_pos q_pos py
  have ymin := mul_le_mul_of_nonneg_left (show Y≤R by linarith only [sy,xn]) q_nn
  have limit := mul_lt_mul_of_pos_left small q_pos
  rcases le_total A X with t|t <;> rcases le_total B Y with w|w <;>
    first | rw [abs_of_nonneg (sub_nonneg.mpr t)] | rw [abs_of_nonpos (sub_nonpos.mpr t)]
  all_goals first | rw [abs_of_nonneg (sub_nonneg.mpr w)] | rw [abs_of_nonpos (sub_nonpos.mpr w)]
  all_goals constructor <;> linarith only [sx,sy,X0,Y0,px,py,tx,ty,tx',ty',slope,xn,qy,qt,qp,limit,ymin,last]

theorem height_bound (v : V) (norm : N v=k) (hk : 0<k) (hl : 0<l)
    (one : k ≤ N (v-l • Model.b)) (two : k ≤ N (v-l • Model.c))
    (above : l ≤ k) : v.2 ≤ l/8 := by
  by_contra! high
  have pos : 0<v.2 := by linarith only [hl,high]
  have sx := (N_major_x v).trans_eq norm
  have sy := (N_major_y v).trans_eq norm
  rw [abs_of_pos pos] at sx sy
  have rate := mul_le_mul_of_nonneg_left above (sub_nonneg.mpr q_lt.le)
  have small : q*l<l := by linarith only [mul_lt_mul_of_pos_right q_lt hl]
  have fix : r^2*l=2*l := by rw [r_sq]
  have h1 := mul_lt_mul_of_pos_right r_lo hl
  have h2 := mul_lt_mul_of_pos_right (show r<1415/1000 from by nlinarith only [r_sq]) hl
  rcases le_total 0 v.1 with plus|minus
  · rw [abs_of_nonneg plus] at sx sy
    refine one.not_gt ?_
    change N (v.1-l*Model.b.1,v.2-l*Model.b.2) < k
    apply below plus pos sx sy <;> simp only [Model.b,q] at * <;>
      linarith only [h1,h2,fix,hl,above,rate,high,small]
  rw [abs_of_nonpos minus] at sx sy
  apply two.not_gt
  rw [←flipX_move.norm]
  change N (-((v-l • Model.c).1),(v-l • Model.c).2) < k
  rw [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,
    neg_sub,show l*Model.c.1-v.1= -v.1-l*(-Model.c.1) by ring]
  apply below (neg_nonneg.mpr minus) pos sx sy <;> simp only [Model.c,q] at * <;>
    linarith only [h1,h2,fix,hl,above,rate,high,small]

end Bend
end Oct.Fill
#print axioms Oct.Fill.Bend.height_bound
