import OctLatticeLayout

/-!
Monotonicity of the octagonal norm under concatenation in an upright cone.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

def Rise (x y : Plane) := |y.pt.1 - x.pt.1| ≤ y.pt.2 - x.pt.2

namespace Rise
variable {x y z : Plane}

theorem trans (h : Rise x y) (k : Rise y z) : Rise x z := by
  unfold Rise at *
  have t := abs_add_le (z.pt.1-y.pt.1) (y.pt.1-x.pt.1)
  rw [sub_add_sub_cancel] at t
  exact t.trans ((add_le_add k h).trans_eq (sub_add_sub_cancel _ _ _))

theorem lengths (h : Rise x y) :
    dist x y = (y.pt.2-x.pt.2) + q * |y.pt.1-x.pt.1| := by
  unfold Rise at h
  rw [dist_comm,Plane.dist_def]
  simp only [N,Prod.fst_sub,Prod.snd_sub,
    abs_of_nonneg ((abs_nonneg _).trans h),max_eq_right h,min_eq_left h]

theorem minor (h : Rise x y) :
    q * |y.pt.1-x.pt.1| ≤ y.pt.2-x.pt.2 :=
  (mul_le_of_le_one_left (abs_nonneg _) q_lt.le).trans h

theorem dominates (h : Rise x y) (k : Rise y z) :
    max (dist x y) (dist y z) ≤ dist x z := by
  rw [h.lengths,k.lengths,(h.trans k).lengths]
  have add (a b c : ℝ) : q * |b-a| ≤ q * (|c-a| + |c-b|) := by
    apply mul_le_mul_of_nonneg_left _ q_nn
    simpa using abs_sub (c-a) (c-b)
  apply max_le
  · linarith only [add x.pt.1 y.pt.1 z.pt.1,k.minor]
  have p := add z.pt.1 y.pt.1 x.pt.1
  rw [abs_sub_comm y.pt.1,abs_sub_comm x.pt.1,abs_sub_comm x.pt.1] at p
  linarith only [p,h.minor]

theorem antisymm (h : Rise x y) (k : Rise y x) : x = y := by
  have a := (le_max_left _ _).trans (h.dominates k)
  rw [dist_self] at a
  exact dist_eq_zero.mp (le_antisymm a dist_nonneg)

theorem model {x : Plane} (hx : x ∈ Six.terminals) : Rise Model.p₀ x ∧ Rise x Model.p₅ := by
  rw [← Model.check_terminals] at hx
  simp only [Model.six,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;>
    simp only [Rise,Model.p₀,Model.p₁,Model.p₂,Model.p₃,Model.p₄,Model.p₅,Model.c,Model.b,
      Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,abs_le] <;>
    constructor <;> linarith only [r_lo,r_hi]

end Rise

/-- One upright copy of the model with lower tip a. -/
def upright (a : Plane) (t : ℝ) (ht : 0 < t) : Block :=
  ⟨a.pt,t,ht,id,.base⟩

theorem upright_rise (a : Plane) (t : ℝ) (ht : 0 < t)
    {x y : Plane} (h : Rise x y) :
    Rise ((upright a t ht).place x) ((upright a t ht).place y) := by
  simp only [Rise,Block.place,upright,id_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left h ht.le

structure Upright (s : Finset Plane) (A : Matrix) (P : List Block)
    (a b : Plane) : Prop where
  layout : Layout s A P
  bottom : a ∈ s
  top : b ∈ s
  span : ∀ x ∈ s, Rise a x ∧ Rise x b

theorem first (a : Plane) (t : ℝ) (ht : 0 < t) :
    Upright (upright a t ht).sites (upright a t ht).threshold [upright a t ht] a
      ((upright a t ht).place Model.p₅) := by
  let u := upright a t ht
  have lo : u.place Model.p₀ = a := by simp [u,Block.place,upright,Model.p₀]
  have a₀ : Model.p₀ ∈ Six.terminals := by rw [← Model.check_terminals];simp [Model.six]
  have a₅ : Model.p₅ ∈ Six.terminals := by rw [← Model.check_terminals];simp [Model.six]
  refine ⟨.one _,mem_image.mpr ⟨_,a₀,lo⟩,mem_image_of_mem _ a₅,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have z := upright_rise a t ht (Rise.model hy).1
  rw [lo] at z
  exact ⟨z,upright_rise a t ht (Rise.model hy).2⟩

end Assembly

end
end Oct.Lattice
