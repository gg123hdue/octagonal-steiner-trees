import OctLatticeChange

/-!
The integer lattice of an arbitrary unit triangle and separation beyond its six steps.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def Hex (i j : ℤ) : Prop :=
  (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i= -1 ∧ j=1) ∨
  (i= -1 ∧ j=0) ∨ (i=0 ∧ j= -1) ∨ (i=1 ∧ j= -1)

def indexPoint (a b : ℝ × ℝ) (i j : ℤ) : ℝ × ℝ :=
  (i:ℝ) • a + (j:ℝ) • b

theorem index_add (a b : ℝ × ℝ) (i j m n : ℤ) :
    indexPoint a b (i+m) (j+n) = indexPoint a b i j + indexPoint a b m n := by
  apply Prod.ext <;> simp [indexPoint] <;> ring

theorem index_sub (a b : ℝ × ℝ) (i j m n : ℤ) :
    indexPoint a b (i-m) (j-n) = indexPoint a b i j - indexPoint a b m n := by
  apply Prod.ext <;> simp [indexPoint] <;> ring

theorem index_neg (a b : ℝ × ℝ) (i j : ℤ) :
    indexPoint a b (-i) (-j) = -indexPoint a b i j := by
  apply Prod.ext <;> simp [indexPoint] <;> ring

variable {a b v : ℝ × ℝ} {i j : ℤ}

theorem Step.index (h : Step a b v) :
    ∃ i j, Hex i j ∧ indexPoint a b i j = v := by
  induction h with
  | first => exact ⟨1,0,by unfold Hex; omega, by simp [indexPoint]⟩
  | second => exact ⟨0,1,by unfold Hex; omega,by simp [indexPoint]⟩
  | third => exact ⟨-1,1,by unfold Hex; omega,
      by simp [indexPoint, sub_eq_add_neg,add_comm]⟩
  | neg _ ih =>
    obtain ⟨k,l,hm,he⟩ := ih
    exact ⟨-k,-l,by unfold Hex at *; omega,by rw [index_neg,he]⟩

theorem Step.unit (h : Step a b v) (ht : UnitTri a b) : N v = 1 := by
  induction h with
  | first => exact ht.first
  | second => exact ht.second
  | third => exact ht.diff
  | neg _ ih => exact (N_neg _).trans ih

theorem Hex.step (h : Hex i j) (a b : ℝ × ℝ) : Step a b (indexPoint a b i j) := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · simpa [indexPoint] using Step.first (a:=a) (b:=b)
  · simpa [indexPoint] using Step.second (a:=a) (b:=b)
  · simpa [indexPoint, sub_eq_add_neg,add_comm] using Step.third (a:=a) (b:=b)
  · simpa [indexPoint] using (Step.first (a:=a) (b:=b)).neg
  · simpa [indexPoint] using (Step.second (a:=a) (b:=b)).neg
  · simpa [indexPoint, sub_eq_add_neg] using (Step.third (a:=a) (b:=b)).neg

/-- A uniform determinant bound, obtained without restricting the orientation. -/
theorem UnitTri.det_sq_gt (h : UnitTri a b) : 1/4 < det a b ^ 2 := by
  have he : 2*dot a b = sqLen a + sqLen b - sqLen (b-a) := by
    simp [dot,sqLen]
    ring
  obtain ⟨hx1,hx2⟩ := unit_sq_bounds h.first
  obtain ⟨hy1,hy2⟩ := unit_sq_bounds h.second
  obtain ⟨hd1,hd2⟩ := unit_sq_bounds h.diff
  have h1 : 0 ≤ dot a b := by linarith
  have h2 : dot a b ≤ 7/12 := by linarith
  have h3 := mul_le_mul hx1 hy1 (by norm_num) (by linarith)
  have h4 := mul_le_mul h2 h2 h1 (by norm_num)
  nlinarith only [h3,h4,det_sq a b]

theorem det_unit_disk {v w : ℝ × ℝ} (hv : N v ≤ 1) (hw : N w ≤ 1) :
    det v w ^ 2 ≤ 1 := by
  have bv : sqLen v ≤ 1 := (N_sq_bounds v).1.trans (by nlinarith [N_nonneg v])
  have bw : sqLen w ≤ 1 := (N_sq_bounds w).1.trans (by nlinarith [N_nonneg w])
  have hw' : 0 ≤ sqLen w := add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (det_le_sq v w).trans (by nlinarith [mul_le_mul bv bw hw' zero_le_one])

private theorem small_int (k : ℤ) {d : ℝ} (hd : 1/4 < d^2)
    (h : ((k:ℝ) * d)^2 ≤ 1) : -2 < k ∧ k < 2 := by
  rw [mul_pow] at h
  have hk : (k:ℝ)^2 < 4 := by
    apply lt_of_not_ge
    intro bad
    linarith [mul_le_mul_of_nonneg_right bad (sq_nonneg d)]
  have hh : (-2:ℝ) < (k:ℝ) ∧ (k:ℝ) < 2 := by
    constructor <;> nlinarith [sq_nonneg ((k:ℝ)-2),sq_nonneg ((k:ℝ)+2)]
  exact_mod_cast hh

theorem UnitTri.short_index (h : UnitTri a b) (hv : N (indexPoint a b i j) ≤ 1) :
    (i=0 ∧ j=0) ∨ Hex i j := by
  have hi := det_unit_disk hv h.second.le
  have hj := det_unit_disk h.first.le hv
  have hs := det_unit_disk hv h.diff.le
  rw [show det (indexPoint a b i j) b = (i:ℝ)*det a b by
    simp [det,indexPoint]; ring] at hi
  rw [show det a (indexPoint a b i j) = (j:ℝ)*det a b by
    simp [det,indexPoint]; ring] at hj
  rw [show det (indexPoint a b i j) (b-a) = ((i+j:ℤ):ℝ)*det a b by
    simp [det,indexPoint]; ring] at hs
  have hh := h.det_sq_gt
  have bi := small_int i hh hi
  have bj := small_int j hh hj
  have bs := small_int (i+j) hh hs
  unfold Hex
  omega

/-- Exactly six nonzero lattice points lie in the closed unit ball. -/
theorem UnitTri.unit_index (h : UnitTri a b) :
    N (indexPoint a b i j) = 1 ↔ Hex i j := by
  constructor
  · intro he
    rcases h.short_index he.le with ⟨rfl,rfl⟩|m
    · simp [indexPoint] at he
    · exact m
  · intro m
    exact (m.step a b).unit h

theorem UnitTri.index_inj (h : UnitTri a b) {m n : ℤ}
    (he : indexPoint a b i j = indexPoint a b m n) : i = m ∧ j = n := by
  have hz : N (indexPoint a b (i-m) (j-n)) = 0 := by
    rw [index_sub,he,sub_self,N_zero]
  rcases h.short_index (i:=i-m) (j:=j-n) (by linarith) with hm | hm
  · omega
  · exact False.elim (zero_ne_one (hz.symm.trans (h.unit_index.mpr hm)))

end
end Oct.Lattice
