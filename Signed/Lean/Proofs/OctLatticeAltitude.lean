import OctLatticeNormalize

/-!
A sharp altitude estimate uniform over all octagonal unit triangles.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

/-- Sharp uniform lower bound on the norm-distance of a unit-triangle
vertex from the opposite line. Twice this equals 3 - sqrt 2. -/
def altitude : ℝ := 1-q/2

theorem altitude_pos : 0 < altitude := by unfold altitude; linarith [q_lt]
theorem altitude_twice : altitude + altitude = 3-r := by unfold altitude q; ring
theorem altitude_gap : 1 < 3-r := by linarith [r_hi]

theorem Move.det_abs {f : (ℝ × ℝ) → ℝ × ℝ} (h : Move f) (a b : ℝ × ℝ) :
    |det (f a) (f b)| = |det a b| := by
  induction h with
  | base => rfl
  | rot _ ih => exact (congrArg abs (cw_det _ _)).trans ih
  | @ref f _ ih =>
    have h' : det (mirror (f a)) (mirror (f b)) = -det (f a) (f b) := by
      simp [det,mirror]
    exact (congrArg abs h').trans ((abs_neg _).trans ih)

theorem Change.area {f : (ℝ × ℝ) → ℝ × ℝ} {a b c d : ℝ × ℝ}
    (h : Change a b c d f) : |det c d| = |det a b| := by
  induction h with
  | sym hf => exact hf.det_abs _ _
  | @swap x y =>
    rw [show det y x = -det x y by unfold det; ring,abs_neg]
  | flip => rw [det_flip,abs_neg]
  | trans _ _ h k => exact k.trans h

/-- The three linear inequalities for a scaled dual octagon. -/
def DualBound (s : ℝ) (a : ℝ × ℝ) :=
  |a.1| ≤ s ∧ |a.2| ≤ s ∧ |a.1| + |a.2| ≤ (1+q)*s

theorem DualBound.det_bound {s : ℝ} {a : ℝ × ℝ} (h : DualBound s a) (z : ℝ × ℝ) :
    |det a z| ≤ s*N z := by
  have hs := le_trans (abs_nonneg _) h.1
  have hm : |det a z| ≤ |a.1| * |z.2| + |a.2| * |z.1| := by
    simpa only [det,abs_mul] using abs_sub (a.1*z.2) (a.2*z.1)
  rcases le_total |z.2| |z.1| with u|u
  · have h1 := mul_le_mul_of_nonneg_right h.2.1 (sub_nonneg.mpr u)
    have h2 := mul_le_mul_of_nonneg_right h.2.2 (abs_nonneg z.2)
    linarith only [hm,h1,h2,mul_le_mul_of_nonneg_left (N_major_x z) hs]
  · have h1 := mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr u)
    have h2 := mul_le_mul_of_nonneg_right h.2.2 (abs_nonneg z.1)
    linarith only [hm,h1,h2,mul_le_mul_of_nonneg_left (N_major_y z) hs]

private theorem side_bound {p : ℝ} (hp : Small p) :
    DualBound (1-q*p) (A p) ∧ DualBound (1-q*p) (B p) ∧ DualBound (1-q*p) (B p-A p) := by
  have hpq := mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr q_lt.le)
  have hp' := mul_le_mul_of_nonneg_left hp.2 q_nn
  have hp₀ := mul_nonneg q_nn hp.1
  have hp₁ := mul_le_of_le_one_left hp.1 q_lt.le
  have hs : 0 ≤ 1-q*p := by linarith [q_lt,hp.2]
  have hb : 0 ≤ (B p).2 := by
    rw [B_y]
    linarith [mul_le_mul_of_nonneg_left (B_x hp.low).2.le q_nn,qu,u_pos]
  have hc : 0 ≤ 1-q*(1/2+p) := by linarith [hp.2,q_lt]
  have hqp : 0 ≤ 1/2+p := by linarith [hp.1]
  have hbp := (B_x hp.low).1
  rw [low_diff]
  simp only [DualBound,abs_neg,abs_of_nonneg hqp,abs_of_nonneg hc,
    abs_of_pos hbp,abs_of_nonneg hb,A,abs_of_nonneg hs,abs_of_nonneg hp.1]
  unfold B
  have h : r*p = p+q*p := by rw [← one_add_q]; ring
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    linarith only [hp.1,hp.2,hpq,hp',hp₀,hp₁,h,q_sq,
      congrArg (fun z : ℝ => z*p) q_sq,one_add_q,r_hi,r_lo]

theorem Step.dual {p : ℝ} (hp : Small p) {w : ℝ × ℝ}
    (h : Step (A p) (B p) w) : DualBound (1-q*p) w := by
  induction h with
  | first => exact (side_bound hp).1
  | second => exact (side_bound hp).2.1
  | third => exact (side_bound hp).2.2
  | neg _ ih => simpa [DualBound] using ih

theorem area_excess (p : ℝ) :
    det (A p) (B p) - altitude*(1-q*p) = (1/2-q)*p + (1+q^2)*p^2 := by
  simp only [det,A,B,altitude,← one_add_q]
  ring

theorem area_bound {p : ℝ} (hp : Small p) :
    altitude*(1-q*p) ≤ det (A p) (B p) := by
  rw [← sub_nonneg,area_excess]
  exact add_nonneg (mul_nonneg (by linarith [one_add_q,r_hi]) hp.1)
    (mul_nonneg (by linarith [sq_nonneg q]) (sq_nonneg _))

theorem UnitTri.altitude_bound {a b : ℝ × ℝ} (h : UnitTri a b) (z : ℝ × ℝ) :
    altitude * |det a z| ≤ |det a b| * N z := by
  obtain ⟨p,f,hp,hf⟩ := h.normalize
  have hg := hf.move
  have hu := (Step.dual hp (hf.step .first)).det_bound (f z)
  rw [hg.det_abs,hg.norm] at hu
  rw [← hf.area,abs_of_pos (low_pos hp.low)]
  calc
    _ ≤ altitude * ((1-q*p) * N z) := mul_le_mul_of_nonneg_left hu altitude_pos.le
    _ = altitude * (1-q*p) * N z := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (area_bound hp) (N_nonneg z)

theorem UnitTri.coordinate {a b : ℝ × ℝ} (h : UnitTri a b) (s t : ℝ) :
    altitude * |t| ≤ N (s • a + t • b) := by
  have ht := h.altitude_bound (s • a + t • b)
  have he : det a (s • a + t • b) = t * det a b := by simp [det]; ring
  rw [he,abs_mul,← mul_assoc,mul_comm (altitude * |t|)] at ht
  exact le_of_mul_le_mul_left ht (abs_pos.mpr h.det_ne)

end
end Oct.Lattice
