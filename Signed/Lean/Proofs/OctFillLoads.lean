import OctFillFlex
import OctPressure

/-! A dual obstruction for a family of simultaneous scale changes. -/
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

namespace Motion

open Oct.Pressure

private theorem realize_real {I : Type} [Fintype I] (f : (I → ℝ) →L[ℝ] ℝ)
    (x : I → ℝ) : f x = ∑ i, x i * f (Pi.single i (1:ℝ)) := by
  have identity : x=∑ i, x i • (Pi.single i (1:ℝ) : I→ℝ) := by
    funext i
    simp only [Finset.sum_apply]
    rw [sum_eq_single i]
    · simp
    · intro j _ ne;simp [ne.symm]
    · simp
  calc
    f x = f (∑ i, x i • (Pi.single i (1:ℝ) : I → ℝ)) := congrArg f identity
    _ = _ := by simp [map_sum]

theorem alternative {I : Type} [Fintype I] (S : Submodule ℝ (I → ℝ)) :
    (∃ x∈S, ∀ i, 0<x i) ∨
    (∃ w : I → ℝ, Mixture w ∧ ∀ x ∈ S, ∑ i, w i * x i = 0) := by
  let O : Set (I→ℝ) := {x | ∀ i, 0<x i}
  by_cases hit : ∃ x ∈S, ∀ i, 0<x i
  · exact .inl hit
  have open' : IsOpen O := by
    change IsOpen {x : I→ℝ | ∀ i, 0<x i}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have convex' : Convex ℝ O := by
    intro x hx y hy α β ha hb sum
    intro i
    change 0<α*x i+β*y i
    rcases ha.eq_or_lt with eq|pos
    · have b : β=1 := by linarith
      rw [← eq,b,zero_mul,one_mul,zero_add];exact hy i
    exact add_pos_of_pos_of_nonneg (mul_pos pos (hx i)) (mul_nonneg hb (hy i).le)
  have apart : Disjoint O (↑S : Set (I→ℝ)) :=
    Set.disjoint_left.mpr (fun x ox sx => hit ⟨x,sx,ox⟩)
  obtain ⟨f,c,test,out⟩ := geometric_hahn_banach_open convex' open' S.convex apart
  have low : c ≤ 0 := by simpa using out 0 S.zero_mem
  have neg : f 1 < 0 := (test 1 (fun _ => one_pos)).trans_le low
  have vanish (x : I→ℝ) (hx : x∈S) : f x=0 := by
    by_contra false'
    have e := out _ (S.smul_mem ((c-1)/f x) hx)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ false'] at e
    linarith
  let w (i : I) := f (Pi.single i (1:ℝ))/f 1
  have pos (i : I) : 0 ≤ w i := by
    apply div_nonneg_of_nonpos (b:=f 1) _ neg.le
    by_contra! ne
    let t := -f 1 / f (Pi.single i (1:ℝ))
    have positive : 0<t := div_pos (neg_pos.mpr neg) ne
    have point : (1:I→ℝ)+t • Pi.single i (1:ℝ) ∈ O := by
      intro j
      by_cases same : i=j
      · subst j;simp;linarith
      simp [same,Ne.symm same]
    have step := test _ point
    rw [map_add,map_smul,smul_eq_mul,show t*f (Pi.single i (1:ℝ))= -f 1 from div_mul_cancel₀ _ ne.ne'] at step
    linarith
  refine .inr ⟨w,⟨pos,?_⟩,?_⟩
  · have total := realize_real f 1
    simp only [Pi.one_apply,one_mul] at total
    unfold w;rw [← sum_div,← total,div_self neg.ne]
  intro x hx
  have eq := realize_real f x
  unfold w
  simp_rw [div_mul_eq_mul_div,mul_comm _ (x _)]
  rw [← sum_div,← eq,vanish _ hx,zero_div]

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.alternative
