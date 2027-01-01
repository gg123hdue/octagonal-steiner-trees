import OctNearAttachment

/-! Quantitative exclusion by an offending pair of unit contacts. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Oct.Recover.Precise
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}


theorem chi_gap {x y : ℝ} : (1-u)*x ≤ y ↔ x ≤ (2+r)*y := by
  have pos : 0 < 2+r := by linarith [r_lo]
  rw [← mul_le_mul_iff_right₀ pos,← mul_assoc,mul_comm (2+r) (1-u)]
  have h : (1-u)*(2+r)=1 := by unfold u;linarith [r_sq]
  rw [h,one_mul]

theorem compare_contact (le : e ≤ d) (pos : 0 < e) (n : N v = 1)
    (val : N (v-w) ≤ u) : N (d • v - e • w) ≤ d-(1-u)*e := by
  rw [show d • v - e • w = (d-e) • v + e • (v-w) by rw [sub_smul,smul_sub]; abel]
  apply le_trans (N_add_le _ _)
  rw [N_smul,N_smul,abs_of_nonneg (sub_nonneg.mpr le),abs_of_pos pos,n]
  linarith only [mul_le_mul_of_nonneg_left val pos.le]

theorem contact_apart (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites)
    (ca : a.Contact z v) (cb : b.Contact z' w) (val : N (v-w) ≤ u) :
    min a.scale b.scale ≤ (2+r) * dist z z' := by
  rw [← chi_gap]
  by_cases near : dist z z' < min a.scale b.scale
  · have lw := contact_bound h ha hb ne za zb near ca cb
    rcases le_total a.scale b.scale with k|k
    · rw [max_eq_right k,N_sub_comm] at lw
      rw [N_sub_comm] at val
      rw [min_eq_left k]
      linarith only [lw,compare_contact k a.pos cb.1 val]
    rw [max_eq_left k] at lw
    rw [min_eq_right k]
    linarith only [lw,compare_contact k b.pos ca.1 val]
  linarith only [le_of_not_gt near,mul_nonneg u_pos.le (le_min a.pos.le b.pos.le)]


open Degree
theorem facing (hx : Right v) (hy : Degree.Left w) : N (v-spin 2 w) ≤ u := by
  rw [spin_two,N_as_max,max_le_iff]
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [Sector.B,C,Model.b,Model.c,mirrorX,Prod.fst_sub,Prod.snd_sub,q] <;>
    rw [abs_of_neg (by linarith only [r_lo,r_hi]),abs_of_pos (by linarith only [r_lo,r_hi])] <;>
    unfold u <;> constructor <;> nlinarith only [r_lo,r_hi,r_sq]


theorem facing_bound (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites)
    (f : Fan a z i) (g : Fan b z' j) (rot : j=(i+2)%8) :
    min a.scale b.scale ≤ (2+r) * dist z z' := by
  obtain ⟨v,l,c⟩ := f.right
  obtain ⟨w,r,d⟩ := g.left
  apply contact_apart h ha hb ne za zb c d
  rw [rot,spin_mod8,spin_sum,← spin_sub,N_spin]
  exact facing l r

theorem near_perp (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites)
    (mx : (z,x) ∈ a.rods) (my : (z',y) ∈ b.rods)
    (orth : dot (x.pt-z.pt) (y.pt-z'.pt) = 0) :
    min a.scale b.scale ≤ (2+r) * dist z z' := by
  obtain ⟨i,f,d,p,dx⟩ := tip_fan za mx
  obtain ⟨j,g,e,k,dy⟩ := tip_fan zb my
  rw [dx,dy] at orth
  have orth' : dot (spin i north) (spin j north) = 0 := by
    have raw : (d*e)*dot (spin i north) (spin j north) = 0 := by
      rw [← orth]
      simp [dot]
      ring
    exact (mul_eq_zero.mp raw).resolve_left (mul_pos p k).ne'
  have v : i<8 := f.bound
  have w : j<8 := g.bound
  have t : j = (i+((j+8-i)%8))%8 := by omega
  have ort : dot north (spin ((j+8-i)%8) north) = 0 := by
    rw [t,spin_mod8,spin_sum,move_dot (spin_move i)] at orth'
    exact orth'
  rcases angle (by omega) ort with m|m
  · exact facing_bound h ha hb ne za zb f g (by omega)
  rw [min_comm,dist_comm]
  exact facing_bound h hb ha ne.symm zb za g f (by omega)


end Oct.Recover.Precise
#print axioms Oct.Recover.Precise.near_perp
