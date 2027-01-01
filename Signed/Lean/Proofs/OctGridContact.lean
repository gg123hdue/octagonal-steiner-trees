import OctGridChain

/-! The three unit contacts behind an extremal lattice tip have
nonnegative supports on the entire rotated extension chain. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



theorem cw_positive (i : Grid) (hi : 0 ≤ i.1) (hj : 0 ≤ i.2) :
    0 ≤ q*(cw (vector i)).1 + (cw (vector i)).2 ∧
    0 ≤ -q*(cw (vector i)).1 + (cw (vector i)).2 ∧
    0 ≤ (cw (vector i)).1+q*(cw (vector i)).2 := by
  have h : cw (vector i) =
      ((i.1:ℝ)*(r/4+1/2)+(i.2:ℝ)*(r/4-1/4),(i.1:ℝ)*(r/4)+(i.2:ℝ)*(r/2+1/4)) := by
    ext <;> simp [cw,vector,Model.b,Model.c,u] <;>
      nlinarith only [congrArg (fun x => (i.1:ℝ)*x) r_sq,congrArg (fun x => (i.2:ℝ)*x) r_sq]
  have a : (0:ℝ) ≤ i.1 := by exact_mod_cast hi
  have b : (0:ℝ) ≤ i.2 := by exact_mod_cast hj
  have e := mul_nonneg a r_nn
  have f := mul_nonneg b (show 0 ≤ r-1/2 by linarith [r_lo])
  rw [h]
  dsimp only [q]
  refine ⟨?_,?_,?_⟩ <;>
    nlinarith only [a,b,e,f,congrArg (fun x => (i.1:ℝ)*x) r_sq,congrArg (fun x => (i.2:ℝ)*x) r_sq]

theorem support_floor (v : V) :
    q*v.1 + v.2 ≤ N v ∧ -q*v.1+v.2 ≤ N v ∧ v.1+q*v.2 ≤ N v := by
  have h := N_major_y v
  have a := mul_le_mul_of_nonneg_left (le_abs_self v.1) q_nn
  have b := mul_le_mul_of_nonneg_left (neg_le_abs v.1) q_nn
  have c := mul_le_mul_of_nonneg_left (le_abs_self v.2) q_nn
  refine ⟨?_,?_,?_⟩ <;> linarith only [h,a,b,c,le_abs_self v.1,le_abs_self v.2,N_major_x v]

theorem contact_support (ranked : 0 ≤ rank i) (ne : i ≠ 0) (near : N (vector i) ≤ 1)
    (hi : 0 ≤ j.1) (hj : 0 ≤ j.2) (hl : 0 ≤ l) (hk : 0 ≤ k) :
    l ≤ N (l • vector i + k • cw (vector j)) := by
  have options : i = (1,0) ∨ i = (0,1) ∨ i = (1,-1) := by
    rcases short_list i near ne with c|c|c|c|c|c <;> simp [c,rank] at ranked ⊢
  obtain ⟨a,b,c⟩ := cw_positive j hi hj
  obtain ⟨a',b',c'⟩ := support_floor (l • vector i + k • cw (vector j))
  rcases options with rfl|rfl|rfl
  · refine le_trans ?_ a'
    have e : q*(vector (1,0)).1+(vector (1,0)).2=1 := by rw [form_b];norm_num
    change l ≤ q*(l*(vector (1,0)).1 + k*(cw (vector j)).1) + (l*(vector (1,0)).2 + k*(cw (vector j)).2)
    linarith only [mul_nonneg hk a,congrArg (fun t => l*t) e]
  · refine le_trans ?_ b'
    have e : -q*(vector (0,1)).1+(vector (0,1)).2=1 := by
      simp [vector,Model.c,q];nlinarith only [r_sq]
    change l ≤ -q*(l*(vector (0,1)).1 + k*(cw (vector j)).1) + (l*(vector (0,1)).2 + k*(cw (vector j)).2)
    linarith only [mul_nonneg hk b,congrArg (fun t => l*t) e]
  refine le_trans ?_ c'
  have e : (vector (1,-1)).1+q*(vector (1,-1)).2=1 := by
    simp [vector,Model.b,Model.c,q];nlinarith only [r_sq]
  change l ≤ (l*(vector (1,-1)).1 + k*(cw (vector j)).1)+q*(l*(vector (1,-1)).2 + k*(cw (vector j)).2)
  linarith only [mul_nonneg hk c,congrArg (fun t => l*t) e]

end Oct.GridProof
#print axioms Oct.GridProof.contact_support
