import OctFineTour

/-! The drawing radius, half-unit mark proximity and midpoint membership
for a grid tile. -/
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

theorem middle_eq (a : Block) :
    Plane.segmentMap (a.place J₁) (a.place J₂) (1/2) = a.place middle := by
  have loc : middle.pt = J₁.pt+(1/2:ℝ) • (J₂.pt-J₁.pt) := by
    ext <;> simp [middle,p₅,J₀,J₁,J₂,Model.b,Model.c,Model.w] <;> ring
  apply Plane.ext
  simp only [Plane.segmentMap,Block.place,loc,a.symmetry.add_eq,a.symmetry.scalar,a.symmetry.sub]
  module

theorem center_ink (i : Grid) : (atGrid i).place middle ∈ part (atGrid i) :=
  ⟨_,copy_edge _ (show (J₁,J₂) ∈ Model.arms by simp [Model.arms]),1/2,by constructor <;> norm_num,
    middle_eq _⟩

private theorem junction_halves (a : Block) :
    dist (a.place J₁) (a.place middle) = a.scale/4 ∧
    dist (a.place J₂) (a.place middle) = a.scale/4 := by
  rw [← middle_eq]
  have one := Plane.segment_length (a.place J₁) (a.place J₂) 0 (1/2)
  have two := Plane.segment_length (a.place J₁) (a.place J₂) 1 (1/2)
  rw [show Plane.segmentMap (a.place J₁) (a.place J₂) 0=a.place J₁ by simp [Plane.segmentMap],
    a.lengths,arm7,Real.dist_eq] at one
  rw [show Plane.segmentMap (a.place J₁) (a.place J₂) 1=a.place J₂ by
    apply Plane.ext;simp [Plane.segmentMap],a.lengths,arm7,Real.dist_eq] at two
  norm_num at one two
  constructor <;> linarith only [one,two]

theorem center_site (i : Grid) :
    ∃ x ∈ (atGrid i).sites, dist x ((atGrid i).place middle) ≤ 1/2 := by
  let a := atGrid i
  refine ⟨_,site a (show p₂ ∈ Model.six by simp [Model.six]),?_⟩
  have h := dist_triangle (a.place p₂) (a.place J₁) (a.place middle)
  rw [a.lengths p₂ J₁,arm2,(junction_halves a).1,show a.scale=1 by rfl] at h
  exact h.trans (by norm_num)

private theorem reach {p t y : Plane} (h : y ∈ Plane.chords.join (b.place p) (b.place t))
    (budget : b.scale*dist p t + dist (b.place t) (b.place middle) ≤ b.scale*((2+u)/2)) :
    dist y (b.place middle) ≤ b.scale*((2+u)/2) := by
  have key := CutImage.along h
  rw [b.lengths] at key
  linarith only [budget,key,dist_triangle y (b.place t) (b.place middle),
    show 0 ≤ dist (b.place p) y from dist_nonneg]

theorem block_radius (b : Block) (x : Plane) (hx : x ∈ part b) :
    dist x (b.place middle) ≤ b.scale*((2+u)/2) := by
  obtain ⟨e,h,xp⟩ := hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
  change x ∈ Plane.chords.join (b.place f.1) (b.place f.2) at xp
  rw [← Model.check_arms] at hf
  have left := dist_triangle (b.place J₀) (b.place J₁) (b.place middle)
  have right := dist_triangle (b.place J₃) (b.place J₂) (b.place middle)
  obtain ⟨lo,hi⟩ := junction_halves b
  rw [b.lengths J₀ J₁,arm6,lo] at left
  rw [b.lengths J₃ J₂,dist_comm J₃,arm8,hi] at right
  simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false] at hf
  have pos := mul_nonneg b.pos.le r_nn
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case inr.inr.inr.inr.inr.inr.inr.inr =>
    have h := CutImage.along xp
    change dist (b.place J₂) x+dist x (b.place J₃)=dist (b.place J₂) (b.place J₃) at h
    rw [b.lengths,arm8] at h
    unfold u
    linarith only [h,hi,b.pos,dist_triangle x (b.place J₂) (b.place middle),dist_comm x (b.place J₂),
      show 0 ≤ dist x (b.place J₃) from dist_nonneg]
  all_goals
    apply reach xp
    dsimp only [Prod.fst,Prod.snd]
    unfold u
  · rw [arm0];linarith only [left]
  · rw [arm1];linarith only [left]
  · rw [arm2];linarith only [lo,pos,b.pos]
  · rw [arm3];linarith only [hi,pos,b.pos]
  · rw [arm4];linarith only [right]
  · rw [arm5];linarith only [right]
  · rw [arm6];linarith only [lo,b.pos]
  rw [arm7];linarith only [hi,pos,b.pos]

theorem radius (i : Grid) (x : Plane) (hx : x ∈ part (atGrid i)) :
    dist x ((atGrid i).place middle) ≤ (2+u)/2 := by
  simpa only [show (atGrid i).scale = 1 by rfl,one_mul] using block_radius _ x hx

end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.center_ink
#print axioms Oct.GridProof.Fine.center_site
#print axioms Oct.GridProof.Fine.radius
