import OctLatticeNormalize

/-!
Dual lower bound excluding a three-mark strict violation.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

theorem polar_center : Polar (-2*q,-(2-r)) := by
  have h1 : Polar (-1,-q) :=
    polar_x (by norm_num) (by rw [abs_neg,abs_of_pos q_pos])
  have h2 : Polar (-q,-1) :=
    polar_y (by rw [abs_neg,abs_of_pos q_pos]) (by norm_num)
  intro v
  calc
    dot (-2*q,-(2-r)) v =
        u * dot (-1,-q) v + (1-u) * dot (-q,-1) v := by
      simp only [dot,u,q]
      linear_combination ((-v.1+v.2)/2)*r_sq
    _ ≤ u*N v + (1-u)*N v := add_le_add
      (mul_le_mul_of_nonneg_left (h1 v) u_pos.le)
      (mul_le_mul_of_nonneg_left (h2 v) (sub_nonneg.mpr u_lt.le))
    _ = N v := by ring

theorem chart_tripod (p : ℝ) (z : ℝ × ℝ) :
    1+u ≤ N z + N (A p - z) + N (B p - z) := by
  have hf : Polar (1,-q) := polar_x (by norm_num) (by rw [abs_neg,abs_of_pos q_pos])
  have hg : Polar (-(q^2),1) := by
    apply polar_y _ (by norm_num)
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg q_nn (sub_nonneg.mpr q_lt.le)]
  have h : dot (-2*q,-(2-r)) (-z) + dot (1,-q) (A p-z) +
      dot (-(q^2),1) (B p-z) = 1+u := by
    simp only [dot,A,B,Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg,q,u]
    linear_combination (z.1+(r-2)*p-1/2)*r_sq
  rw [← h,← N_neg z]
  exact add_le_add (add_le_add (polar_center _) (hf _)) (hg _)

/-- Any junction for any unit triangle has cost at least 1+√2/2.
The proof requires neither a specified sector nor a nonnegative orientation. -/
theorem UnitTri.tripod_bound {a b : ℝ × ℝ} (ht : UnitTri a b) (z : ℝ × ℝ) :
    1+u ≤ N z + N (a-z) + N (b-z) := by
  obtain ⟨p,_,_,hc⟩ := ht.normalize
  obtain ⟨w,hw⟩ := hc.tripod z
  rw [← hw]
  exact chart_tripod p w

theorem UnitTri.tripod_strict {a b : ℝ × ℝ} (ht : UnitTri a b) (z : ℝ × ℝ) :
    2*((7+r)/10) < N z + N (a-z) + N (b-z) := by
  apply lt_of_lt_of_le _ (ht.tripod_bound z)
  unfold u
  linarith [r_lo]

end
end Oct.Lattice
