import OctLatticeInteger

/-!
The six directed steps in positive cyclic order and the ear update.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def spoke (a b : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => a
  | 1 => b
  | 2 => b-a
  | 3 => -a
  | 4 => -b
  | _ => a-b

variable {a b v w : ℝ × ℝ} {i : ℕ}

theorem six_cases (h : i < 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega

theorem spoke_step (a b : ℝ × ℝ) (hi : i < 6) : Step a b (spoke a b i) := by
  rcases six_cases hi with (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact .first
  · exact .second
  · exact .third
  · exact .neg .first
  · exact .neg .second
  · simpa [spoke] using (Step.third (a:=a) (b:=b)).neg

theorem spoke_rev (a b : ℝ × ℝ) (hi : i < 6) :
    spoke a b ((i+3)%6) = -spoke a b i := by
  rcases six_cases hi with (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num [spoke]

theorem Step.spoke_index (h : Step a b v) :
    ∃ i : ℕ, i < 6 ∧ spoke a b i = v := by
  induction h with
  | first => exact ⟨0,by decide,rfl⟩
  | second => exact ⟨1,by decide,rfl⟩
  | third => exact ⟨2,by decide,rfl⟩
  | neg _ ih =>
    obtain ⟨i,hi,hv⟩ := ih
    exact ⟨(i+3)%6,by omega,by rw [spoke_rev a b hi,hv]⟩

theorem spoke_diff (a b : ℝ × ℝ) (hi : i < 6) :
    spoke a b ((i+1)%6) - spoke a b i = spoke a b ((i+2)%6) := by
  rcases six_cases hi with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
    apply Prod.ext <;> norm_num [spoke] <;> ring

theorem spoke_det (a b : ℝ × ℝ) (hi : i < 6) :
    det (spoke a b i) (spoke a b ((i+1)%6)) = det a b := by
  rcases six_cases hi with (rfl|rfl|rfl|rfl|rfl|rfl) <;>
    norm_num [spoke,det] <;> ring

theorem UnitTri.spoke_pair (h : UnitTri a b) (hi : i < 6) :
    UnitTri (spoke a b i) (spoke a b ((i+1)%6)) := by
  refine ⟨(spoke_step a b hi).unit h,(spoke_step a b (by omega)).unit h,?_⟩
  rw [spoke_diff a b hi]
  exact (spoke_step a b (by omega)).unit h

/-- Either side of a marked edge can be propagated even if distant
vertices happen to have equal planar developments. -/
theorem Step.advance (hv : Step a b v) (h : UnitTri a b) (ht : UnitTri v w) :
    Step a b w := by
  obtain ⟨i,hi,rfl⟩ := hv.spoke_index
  rcases third_choices (h.spoke_pair hi) ht with he|he
  · rw [he]
    exact spoke_step a b (by omega)
  · rw [he,← neg_sub,spoke_diff a b hi]
    exact (spoke_step a b (by omega)).neg

/-- For a positively oriented ear, the closing side has index i+1
and the second boundary edge has index i+2 modulo six. -/
theorem UnitTri.ear (h : UnitTri a b) (hd : 0 < det a b) (hi : i < 6)
    (he : UnitTri (spoke a b i) w) (hp : 0 < det (spoke a b i) w) :
    w = spoke a b ((i+1)%6) ∧ w-spoke a b i = spoke a b ((i+2)%6) := by
  have hx := third_unique he (h.spoke_pair hi) hp (by rw [spoke_det a b hi]; exact hd)
  exact ⟨hx,by rw [hx,spoke_diff a b hi]⟩

end
end Oct.Lattice
