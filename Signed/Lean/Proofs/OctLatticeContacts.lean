import OctLatticeTips

/-!
Contact supports and unit lengths, constructed before invoking stress balance.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

/-- Antisymmetrize independent norming selections. This works even on
a corner direction where the supporting functional need not be unique. -/
theorem antisymmetric_supports :
    ∃ h : ℝ × ℝ → ℝ × ℝ, (∀ v, Supports v (h v)) ∧ ∀ v, h (-v) = -h v := by
  choose f hf he using norming
  let h (v : ℝ × ℝ) := (1/2:ℝ) • (f v - f (-v))
  refine ⟨h,?_,?_⟩
  · intro v
    have eval (w : ℝ × ℝ) : dot (h v) w = (dot (f v) w + dot (f (-v)) (-w))/2 := by
      simp [dot,h]; ring
    refine ⟨?_,?_⟩
    · rw [eval,he,he,N_neg]
      ring
    · intro w
      have h1 := hf v w
      have h2 := hf (-v) (-w)
      rw [N_neg] at h2
      rw [eval]
      linarith only [h1,h2]
  · intro v
    unfold h
    rw [neg_neg,← neg_sub (f v) (f (-v)),smul_neg]

variable {ι X : Type*} {m : ι → X} {x : X → ℝ × ℝ} {D : ι → ι → ℝ}

theorem contacts (sep : ∀ i j, i ≠ j → 1 ≤ D i j)
    (edge : ∀ i j, i ≠ j → D i j = 1 → N (x (m j)-x (m i)) = 1) :
    ∃ g, Pressure.Contact m x D g ∧ ∀ i j, g (j,i) = -g (i,j) := by
  obtain ⟨h,hs,ho⟩ := antisymmetric_supports
  refine ⟨fun e => h (x (m e.2) - x (m e.1)),⟨sep,?_⟩,?_⟩
  · exact fun e hn he => ⟨edge _ _ hn he,hs _⟩
  · exact fun i j => by simp only [←neg_sub (x (m j)) (x (m i)),ho]

variable {E : ι → ι → Prop} {v : ι} {p : ι → ℝ × ℝ} {c : Chart E p v}

theorem Chart.unit (c : Chart E p v) {i j : ι} (h : E i j) :
    N (p j-p i) = 1 := by
  have hh := c.code h
  have ht := low_triangle (phase_small c.bounds).low
  have he := (spoke_step (A (phase c.s)) (B (phase c.s)) hh.1).unit ht
  have hw : N (c.pos j - c.pos i) = 1 := by rw [hh.2,N_spin,he]
  rwa [Chart.pos,Chart.pos,← reflect_sub,sub_sub_sub_cancel_right,N_reflect] at hw

end
end Oct.Lattice
