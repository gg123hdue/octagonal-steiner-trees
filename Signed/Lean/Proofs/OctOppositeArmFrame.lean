import OctOppositeArmModel

/-! The side contact identifies the frame. In the surviving frame
the scaled cross-block inequality forces equal scales. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z : Plane}
    {d e : ℝ} {v w : V} {F G : V → V}

open Oct.Smooth hiding V
theorem line_choice (hf : Move F) (fix : F sw = sw) (x : V) :
    F x = x ∨ F x = (x.2,x.1) := by
  have a := hf.euclidean x
  have b := hf.euclidean (x-sw)
  rw [hf.sub,fix] at b
  simp only [sqLen,sq,sw,Prod.fst_sub,Prod.snd_sub] at a b
  have h : (F x).1+(F x).2=x.1+x.2 := by
    apply mul_left_cancel₀ u_pos.ne'
    linarith only [a,b]
  have k : ((F x).1-x.1)*((F x).1-x.2)=0 := by
    nlinarith only [a,congrArg (fun w : ℝ => w^2) (show (F x).2 = x.1+x.2-(F x).1 by linarith only [h])]
  rcases mul_eq_zero.mp k with k|k
  · left; ext <;> linarith
  right; ext <;> linarith

private theorem close : N (Model.c + (Model.c.2,Model.c.1)) < 1 := by
  rw [N_as_max,max_lt_iff]
  simp only [Model.c,Prod.fst_add,Prod.snd_add,q]
  rw [abs_of_pos (by linarith only [r_hi]),abs_of_pos (by linarith only [r_hi])]
  constructor <;> nlinarith only [r_lo,r_hi,r_sq]

theorem side_neg (hf : Move F) (hg : Move G) (dir : G sw = - F sw)
    (sep : 1 ≤ N (F Model.c-G Model.c)) : G Model.c = -F Model.c := by
  obtain ⟨f,hf',lf,rf⟩ := hf.inverse
  let K : V → V := fun x => f (-G x)
  have hk : Move K := hf'.comp (neg_move.comp hg)
  have k : K sw = sw := by simp only [K,dir,neg_neg,lf _]
  rcases line_choice hk k Model.c with p|p
  · have t := congrArg F p
    simp only [K,rf _] at t
    rw [← t,neg_neg]
  have t := congrArg F p
  simp only [K,rf _] at t
  rw [sub_eq_add_neg,t,← hf.add_eq,hf.norm] at sep
  exact (close.not_ge sep).elim

end Oct.Recover
