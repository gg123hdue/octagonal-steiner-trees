import OctImageSubsets
import OctDirectConnectedCapture
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Model

private theorem reach {p q j : Plane} (h : x ∈ Plane.chords.join (b.place p) (b.place q))
    (h₁ : dist p q + dist q j ≤ (3+r)/4) :
    dist x (b.place j) ≤ b.scale*((3+r)/4) := by
  have k := CutImage.along h
  apply (dist_triangle _ (b.place q) _).trans
  rw [b.lengths] at k
  rw [b.lengths]
  linarith only [k,(show 0 ≤ dist (b.place p) x from dist_nonneg),mul_le_mul_of_nonneg_left h₁ b.pos.le]

private theorem source {p q : Plane} (h : x ∈ Plane.chords.join (b.place p) (b.place q))
    (h₁ : dist p q ≤ (3+r)/4) :
    dist x (b.place p) ≤ b.scale*((3+r)/4) := by
  have k := CutImage.along h
  rw [b.lengths] at k
  rw [dist_comm]
  linarith only [k,(show 0 ≤ dist x (b.place q) from dist_nonneg),mul_le_mul_of_nonneg_left h₁ b.pos.le]

private theorem balls (hx : x ∈ part b) :
    dist x (b.place J₁) ≤ b.scale*((3+r)/4) ∨
    dist x (b.place J₂) ≤ b.scale*((3+r)/4) := by
  obtain ⟨e,h,xp⟩ := hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
  change x ∈ Plane.chords.join (b.place f.1) (b.place f.2) at xp
  rw [← Model.check_arms] at hf
  simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; apply reach xp; dsimp
    rw [arm0,arm6]; linarith [r_lo]
  · left; apply reach xp; dsimp
    rw [arm1,arm6]; linarith [r_lo]
  · left; apply reach xp; dsimp
    rw [arm2,dist_self]; linarith [r_lo]
  · right; apply reach xp; dsimp
    rw [arm3,dist_self]; linarith [r_lo]
  · right; apply reach xp; dsimp
    rw [arm4,dist_comm J₃,arm8]; linarith [r_lo]
  · right; apply reach xp; dsimp
    rw [arm5,dist_comm J₃,arm8]; linarith [r_lo]
  · left; apply reach xp; dsimp
    rw [arm6,dist_self]; linarith [r_lo]
  · left; apply source xp; dsimp
    rw [arm7]; linarith [r_lo]
  · right; apply source xp; dsimp
    rw [arm8]; linarith [r_lo]

theorem part_sharp (hx : x ∈ part b) (hy : y ∈ part b) :
    dist x y ≤ (2+u)*b.scale := by
  have m := b.lengths J₁ J₂
  rw [arm7] at m
  unfold u
  have pos := b.pos
  rcases balls hx with h|h <;> rcases balls hy with k|k
  · linarith only [h,k,pos,dist_triangle_right x y (b.place J₁)]
  · linarith only [h,k,m,dist_triangle x (b.place J₁) y,dist_triangle_right (b.place J₁) y (b.place J₂)]
  · linarith only [h,k,m,dist_triangle_right x y (b.place J₁),dist_triangle_right x (b.place J₁) (b.place J₂)]
  linarith only [h,k,pos,dist_triangle_right x y (b.place J₂)]

theorem part_diam (hx : x ∈ part b) (hy : y ∈ part b) :
    dist x y ≤ 4*b.scale :=
  (part_sharp hx hy).trans (mul_le_mul_of_nonneg_right (by unfold u; linarith [r_hi]) b.pos.le)

end Oct.NearBlocks
#print axioms Oct.NearBlocks.part_sharp
