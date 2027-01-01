import OctFineModelShift
import OctFineRadius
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
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


theorem coord_inj (p : axis x=axis y) (h : other x=other y) : x=y := by
  have s : skew x=skew y := by unfold other at h;linarith
  unfold axis at p
  have a : q*(x.pt.1-y.pt.1)+(x.pt.2-y.pt.2)=0 := by linarith
  have b : -(x.pt.1-y.pt.1)+q*(x.pt.2-y.pt.2)=0 := by
    rw [skew,skew,div_left_inj₀ (by linarith [r_lo] : 4*(r-1/2) ≠ 0)] at s
    linarith
  have h0 : (q^2+1)*(x.pt.1-y.pt.1)=0 := by linear_combination q*a-b
  have h1 := (mul_eq_zero.mp h0).resolve_left (by positivity)
  apply Plane.ext
  apply Prod.ext (sub_eq_zero.mp h1)
  rw [h1,mul_zero,zero_add] at a
  exact sub_eq_zero.mp a

theorem small_drift {d e : ℝ} (hd : |d| ≤ 1/2) (he : |e| ≤ 1/2) :
    N (driftVec d e) ≤ 4 := by
  have b : N Model.b=1 := by
    have v := dist_comm p₁ p₀
    rw [d01] at v;simpa [Plane.dist_def,p₀,p₁] using v
  have c : N Model.c=1 := by
    have v := dist_comm p₂ p₀
    rw [d02] at v;simpa [Plane.dist_def,p₀,p₂] using v
  unfold driftVec
  apply (N_add_le ..).trans
  rw [N_smul,N_smul,b,c,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
  rw [abs_le] at hd he
  cases le_total (d+e) 0 with
  | inl a =>
    rw [abs_of_nonpos a]
    rcases le_total (d-e) 0 with l|l
    · rw [abs_of_nonpos l];linarith
    rw [abs_of_nonneg l];linarith
  | inr a =>
    rw [abs_of_nonneg a]
    rcases le_total (d-e) 0 with l|l
    · rw [abs_of_nonpos l];linarith
    rw [abs_of_nonneg l];linarith

theorem center_gap {i : Grid} (a : |row x - (i.1:ℝ)/2| ≤ 1/2)
    (b : |col x - (i.2:ℝ)/2| ≤ 1/2) : dist x ((atGrid i).place middle) ≤ 4 := by
  let y := (atGrid i).place middle
  have hy : y.pt=middle.pt+driftVec ((i.1:ℝ)/2) ((i.2:ℝ)/2) := by
    simp only [y,atGrid,Switch.shift,Block.place,one_smul,Switch.vector,start,driftVec,id_eq,
      Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
    rw [add_comm]
    congr 2 <;> module
  obtain ⟨p,q⟩ := translate_pair middle y _ _ hy
  let d := row x-(i.1:ℝ)/2
  let e := col x-(i.2:ℝ)/2
  let z : Plane := ⟨y.pt+driftVec d e⟩
  obtain ⟨g,h⟩ := translate_pair y z d e rfl
  have eq : x=z := by
    simp only [d,e,row,col] at g h
    apply coord_inj <;> linarith
  have cut : x.pt-y.pt=driftVec d e := by
    conv_lhs => rw [eq]
    exact add_sub_cancel_left .. 
  change N (x.pt-y.pt) ≤ 4
  rw [cut];exact small_drift a b

end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.center_gap
