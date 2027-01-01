import OctFineModelCost

/-! A witness strictly between the first two junctions. -/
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

def gapModel : Plane := ⟨(-q/4,(1+r)/4)⟩

private theorem gap_on (b : Block) : b.place gapModel ∈ part b := by
  refine ⟨(b.place J₀,b.place J₁),copy_edge b (by simp [Model.arms]),3*r-4,?_,?_⟩
  · constructor <;> linarith [r_lo,r_hi]
  change Plane.segmentMap (b.place J₀) (b.place J₁) (3*r-4) = b.place gapModel
  have loc : gapModel.pt = J₀.pt+(3*r-4) • (J₁.pt-J₀.pt) := by
    ext <;> simp [gapModel,J₀,J₁,Model.w,q] <;> linarith only [r_sq]
  apply Plane.ext
  simp only [Plane.segmentMap,Block.place,loc,b.symmetry.add_eq,b.symmetry.scalar,b.symmetry.sub]
  module

private theorem facet_pair (v : V) : -v.1-q*v.2 ≤ N v ∧ v.1-q*v.2 ≤ N v ∧
    v.2 ≤ N v ∧ -v.2 ≤ N v := by
  have x := N_major_x v
  have y := snd_le_N v
  have b := mul_le_mul_of_nonneg_left (neg_le_abs v.2) q_nn
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [x,y,b,le_abs_self v.1,neg_le_abs v.1,le_abs_self v.2,neg_le_abs v.2]

private theorem model_radius {v : Plane} (m : v ∈ Model.six) :
    (3*r-2)/4 ≤ dist gapModel v := by
  have f := facet_pair (gapModel.pt-v.pt)
  rw [Plane.dist_def]
  simp only [Model.six,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [gapModel,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,q] at f ⊢ <;>
    linarith only [f,r_sq,r_lo,r_hi]

theorem fine_gap (b : Block) :
    ∃ z ∈ part b, ∀ v ∈ b.sites, b.scale*((3*r-2)/4) ≤ dist z v := by
  refine ⟨_,gap_on b,?_⟩
  intro v hv
  obtain ⟨a,ma,rfl⟩ := mem_image.mp hv
  rw [b.lengths]
  exact mul_le_mul_of_nonneg_left (model_radius (check_terminals.symm ▸ ma)) b.pos.le

end Oct.GridProof
#print axioms Oct.GridProof.fine_gap
