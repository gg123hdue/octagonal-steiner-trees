import OctLatticeFace

/-!
Uniqueness of equilateral completion on either side, via two supporting covectors.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

/-- The three sides of the triangle with vertices 0, a, b have norm one. -/
structure UnitTri (a b : ℝ × ℝ) : Prop where
  first : N a = 1
  second : N b = 1
  diff : N (b-a) = 1

variable {a b c : ℝ × ℝ}

theorem UnitTri.swap (h : UnitTri a b) : UnitTri b a :=
  ⟨h.second,h.first,(N_sub_comm a b).trans h.diff⟩

theorem UnitTri.flip (h : UnitTri a b) : UnitTri a (a-b) := by
  refine ⟨h.first, h.swap.diff, ?_⟩
  rw [sub_right_comm, sub_self, zero_sub, N_neg, h.second]

theorem UnitTri.det_ne (h : UnitTri a b) : det a b ≠ 0 :=
  unit_det_ne h.first h.second h.swap.diff

theorem det_flip (a b : ℝ × ℝ) : det a (a-b) = -det a b := by
  simp [det]
  ring

/-- Both strict signs come from excluding a whole unit chord in one face.
The signs will be used to avoid extracting extrema of parallel sections. -/
theorem UnitTri.support_signs (h : UnitTri a b) :
    (∃ f, Polar f ∧ dot f b = 1 ∧ 0 < dot f a) ∧
    (∃ g, Polar g ∧ dot g (b-a) = 1 ∧ -1 ≤ dot g a ∧ dot g a < 0) := by
  obtain ⟨f,hf,ef⟩ := norming b
  obtain ⟨g,hg,eg⟩ := norming (b-a)
  rw [h.second] at ef
  rw [h.diff] at eg
  have hc : N (b + (b-a)) < 2 := unit_sum_lt h.second h.diff (by simpa using h.first)
  have af := (hf (b+(b-a))).trans_lt hc
  have ag := (hg (b+(b-a))).trans_lt hc
  have low := hg (-a)
  rw [dot_add, dot_sub] at af
  rw [dot_add] at ag
  rw [dot_sub] at eg
  rw [dot_neg, N_neg, h.first] at low
  refine ⟨⟨f,hf,ef,by linarith⟩,⟨g,hg,?_,by linarith,?_⟩⟩
  · rw [dot_sub]
    exact eg
  · rw [dot_sub] at ag
    linarith

private theorem cramer (f a b c : ℝ × ℝ) :
    det a c * dot f b = det a b * dot f c + det b c * dot f a := by
  unfold det dot
  ring

private theorem third_le (hb : UnitTri a b) (hc : UnitTri a c)
    (hp : 0 < det a b) (hle : det a b ≤ det a c) : b = c := by
  obtain ⟨⟨f,hf,ef,pf⟩,⟨g,hg,eg,lg,ng⟩⟩ := hb.support_signs
  have hfc : dot f c ≤ 1 := (hf c).trans_eq hc.second
  have hgc : dot g (c-a) ≤ 1 := (hg (c-a)).trans_eq hc.diff
  have e1 : det a c ≤ det a b + det b c * dot f a := by
    have hm := mul_le_mul_of_nonneg_left hfc hp.le
    have he := cramer f a b c
    rw [ef] at he
    linarith
  have e2 : det a c ≤ det a b + (det b c + det a b - det a c) * dot g a := by
    have hm := mul_le_mul_of_nonneg_left hgc hp.le
    have he : det a c * dot g (b-a) =
        det a b * dot g (c-a) + (det b c + det a b - det a c) * dot g a := by
      rw [dot_sub, dot_sub]
      linarith only [cramer g a b c]
    rw [eg] at he
    linarith
  have h0 : 0 ≤ det b c * dot g a := by
    linarith only [e2, mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr lg)]
  have hbc : det b c ≤ 0 :=
    le_of_not_gt (fun h => (mul_neg_of_pos_of_neg h ng).not_ge h0)
  have hc' : det b c = 0 := by
    apply le_antisymm hbc
    apply le_of_not_gt
    intro h
    linarith only [mul_neg_of_neg_of_pos h pf, e1, hle]
  rw [hc', zero_mul, add_zero] at e1
  have hdet := le_antisymm hle e1
  have hz := (hp.trans_le hle).ne'
  have e (f : ℝ × ℝ) : dot f b = dot f c := by
    apply mul_left_cancel₀ hz
    rw [cramer f a b c, hdet, hc', zero_mul, add_zero]
  exact Prod.ext (by simpa [dot] using e (1,0)) (by simpa [dot] using e (0,1))

/-- Uniqueness of the third point on the positive side of the oriented base. -/
theorem third_unique (hb : UnitTri a b) (hc : UnitTri a c)
    (pb : 0 < det a b) (pc : 0 < det a c) : b = c := by
  rcases le_total (det a b) (det a c) with h|h
  · exact third_le hb hc pb h
  · exact (third_le hc hb pc h).symm

/-- An undirected unit edge has exactly the two possible completions whenever
one is known. This also applies to repeated geometric images in a disk. -/
theorem third_choices (hb : UnitTri a b) (hc : UnitTri a c) : c = b ∨ c = a-b := by
  rcases lt_or_gt_of_ne hb.det_ne with hb'|hb' <;>
    rcases lt_or_gt_of_ne hc.det_ne with hc'|hc'
  · left
    have he := third_unique hc.flip hb.flip (by rw [det_flip]; linarith)
      (by rw [det_flip]; linarith)
    simpa using he
  · right
    exact third_unique hc hb.flip hc' (by rw [det_flip]; linarith)
  · right
    have he := third_unique hb hc.flip hb' (by rw [det_flip]; linarith)
    rw [he, sub_sub_cancel]
  · exact Or.inl (third_unique hc hb hc' hb')

end
end Oct.Lattice
