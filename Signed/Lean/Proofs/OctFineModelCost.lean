import OctFineModelShift

/-! The projected total variation of the nine segments. In rotated coordinates
both projections are explicit affine functions of the model coordinates. -/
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

variable {L : ℝ}

def firstCost (d : V) : ℝ := (d.1+q*d.2)/4
def secondCost (d : V) : ℝ := ((13-2*r)*d.1+(3*r-9)*d.2)/28
def tax (d : V) : ℝ := |firstCost d|+|secondCost d|

theorem fine_axis (hl : 0<L) (v : V) (x : Plane) :
    axis ((fineBlock L hl v).place x) = axis ⟨v⟩ + L*firstCost x.pt := by
  simp [axis,Block.place,fineBlock,Lattice.turn,firstCost,q,u]
  linear_combination (L*(x.pt.1-x.pt.2)/8)*r_sq

theorem fine_other (hl : 0<L) (v : V) (x : Plane) :
    other ((fineBlock L hl v).place x) = other ⟨v⟩ + L*secondCost x.pt := by
  rw [other,other,fine_axis]
  have frac : (4*(r-1/2))⁻¹=(2*r+1)/14 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination 4/7*r_sq
  simp only [skew,div_eq_mul_inv]
  rw [div_eq_mul_inv (1:ℝ) 2] at frac
  rw [frac]
  simp only [Block.place,fineBlock,Lattice.turn,u,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,firstCost,secondCost,q]
  ring_nf
  nlinarith only [congrArg (fun t => L*x.pt.1*t) r_sq,congrArg (fun t => L*x.pt.2*t) r_sq,
    congrArg (fun t => L*x.pt.1*r*t) r_sq,congrArg (fun t => L*x.pt.2*r*t) r_sq]

theorem rod_value (hl : 0<L) (v : V) (x y : Plane) :
    variation ((fineBlock L hl v).place x,(fineBlock L hl v).place y) = L*tax (x.pt-y.pt) := by
  simp only [variation,fine_axis,fine_other,add_sub_add_left_eq_sub,← mul_sub,
    abs_mul,abs_of_pos hl,tax,← mul_add]
  congr 1
  simp only [firstCost,secondCost,Prod.fst_sub,Prod.snd_sub]
  rw [show (x.pt.1+q*x.pt.2)/4-(y.pt.1+q*y.pt.2)/4 =
      (x.pt.1-y.pt.1+q*(x.pt.2-y.pt.2))/4 by ring,
    show ((13-2*r)*x.pt.1+(3*r-9)*x.pt.2)/28-((13-2*r)*y.pt.1+(3*r-9)*y.pt.2)/28 =
      ((13-2*r)*(x.pt.1-y.pt.1)+(3*r-9)*(x.pt.2-y.pt.2))/28 by ring]

local macro "fine_num" : tactic => `(tactic|
  (simp [firstCost,secondCost,p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.b,Model.c,Model.w,q,u] <;>
    linarith only [r_lo,r_hi,r_sq]))

private theorem rate_pp {v : V} {a : ℝ} (h : 0 ≤ firstCost v) (k : 0 ≤ secondCost v)
    (e : firstCost v+secondCost v=a) : tax v=a := by rw [tax,abs_of_nonneg h,abs_of_nonneg k,e]

private theorem rate_np {v : V} {a : ℝ} (h : firstCost v ≤ 0) (k : 0 ≤ secondCost v)
    (e : -firstCost v+secondCost v=a) : tax v=a := by rw [tax,abs_of_nonpos h,abs_of_nonneg k,e]

private theorem cost_table :
    tax (p₀.pt-J₀.pt) = (1+2*r)/28 ∧
    tax (p₁.pt-J₀.pt) = (4+r)/28 ∧
    tax (p₂.pt-J₁.pt) = (4+r)/56 ∧
    tax (p₃.pt-J₂.pt) = (4+r)/56 ∧
    tax (p₄.pt-J₃.pt) = (4+r)/28 ∧
    tax (p₅.pt-J₃.pt) = (1+2*r)/28 ∧
    tax (J₀.pt-J₁.pt) = (12+3*r)/56 ∧
    tax (J₁.pt-J₂.pt) = (1+2*r)/28 ∧
    tax (J₂.pt-J₃.pt) = (12+3*r)/56 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply rate_np <;> fine_num
  · apply rate_pp <;> fine_num
  · rw [tax,show firstCost (p₂.pt-J₁.pt)= -firstCost (p₃.pt-J₂.pt) by fine_num,
      show secondCost (p₂.pt-J₁.pt)= -secondCost (p₃.pt-J₂.pt) by fine_num,abs_neg,abs_neg]
    exact rate_pp (v:=p₃.pt-J₂.pt) (by fine_num) (by fine_num) (by fine_num)
  · apply rate_pp <;> fine_num
  · rw [tax,show firstCost (p₄.pt-J₃.pt)= -firstCost (p₁.pt-J₀.pt) by fine_num,
      show secondCost (p₄.pt-J₃.pt)= -secondCost (p₁.pt-J₀.pt) by fine_num,abs_neg,abs_neg]
    exact rate_pp (v:=p₁.pt-J₀.pt) (by fine_num) (by fine_num) (by fine_num)
  · rw [tax,show firstCost (p₅.pt-J₃.pt)= -firstCost (p₀.pt-J₀.pt) by fine_num,
      show secondCost (p₅.pt-J₃.pt)= -secondCost (p₀.pt-J₀.pt) by fine_num,abs_neg,abs_neg]
    exact rate_np (v:=p₀.pt-J₀.pt) (by fine_num) (by fine_num) (by fine_num)
  · apply rate_pp <;> fine_num
  · apply rate_np <;> fine_num
  apply rate_pp <;> fine_num

theorem fine_cost (hl : 0<L) (v : V) :
    (((fineBlock L hl v).rods.map variation).sum) = L*((27+12*r)/28) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := cost_table
  rw [Block.rods,push,← Model.check_arms]
  simp only [Model.arms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rod_value,
    a0,a1,a2,a3,a4,a5,a6,a7,a8]
  ring

end Oct.GridProof
#print axioms Oct.GridProof.fine_cost
