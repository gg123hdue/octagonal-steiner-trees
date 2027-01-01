import OctLatticeFormula

/-!
Tracking the six directions and three-arm costs through changes of basis.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

/-- An elementary step may also be read in the opposite orientation. -/
inductive Step (a b : ℝ × ℝ) : (ℝ × ℝ) → Prop
  | first : Step a b a
  | second : Step a b b
  | third : Step a b (b-a)
  | neg {x} : Step a b x → Step a b (-x)

/-- The changes used below are actual isometries or re-orderings of the
three vertices, including a central half-turn around the base midpoint. -/
inductive Change : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) →
    ((ℝ × ℝ) → ℝ × ℝ) → Prop
  | sym {a b f} (hf : Move f) : Change a b (f a) (f b) f
  | swap {a b} : Change a b b a (fun x => x)
  | flip {a b} : Change a b a (a-b) (fun x => x)
  | trans {a b c d e g f h} : Change a b c d f → Change c d e g h →
        Change a b e g (fun x => h (f x))

variable {a b c d x : ℝ × ℝ} {f : (ℝ × ℝ) → ℝ × ℝ}

theorem Change.move (h : Change a b c d f) : Move f := by
  induction h with
  | sym hf => exact hf
  | swap | flip => exact Move.base
  | trans _ _ ih1 ih2 => exact ih2.comp ih1

theorem Move.neg {f : (ℝ × ℝ) → ℝ × ℝ} (hf : Move f) (x : ℝ × ℝ) :
    f (-x) = -f x := by
  have h0 : f 0 = 0 := (N_eq_zero_iff _).mp ((hf.norm 0).trans N_zero)
  simpa [h0] using hf.sub 0 x

theorem Change.step (h : Change a b c d f) (hx : Step a b x) : Step c d (f x) := by
  induction h generalizing x with
  | sym hf =>
    induction hx with
    | first => exact .first
    | second => exact .second
    | third => rw [hf.sub]; exact .third
    | neg _ ih => rw [hf.neg]; exact .neg ih
  | @swap a b =>
    induction hx with
    | first => exact .second
    | second => exact .first
    | third => simpa only [neg_sub] using (Step.third (a:=b) (b:=a)).neg
    | neg _ ih => exact .neg ih
  | @flip a b =>
    induction hx with
    | first => exact .first
    | second => simpa using (Step.third (a:=a) (b:=a-b)).neg
    | third => simpa only [neg_sub] using (Step.second (a:=a) (b:=a-b)).neg
    | neg _ ih => exact .neg ih
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hx)

/-- Every three-arm competitor for the old triangle gives one of equal
cost for the re-anchored triangle. -/
theorem Change.tripod (h : Change a b c d f) (z : ℝ × ℝ) :
    ∃ w, N w + N (c-w) + N (d-w) = N z + N (a-z) + N (b-z) := by
  induction h generalizing z with
  | @sym a b f hf =>
    exact ⟨f z, by rw [← hf.sub, ← hf.sub, hf.norm, hf.norm, hf.norm]⟩
  | swap => exact ⟨z,by ring⟩
  | @flip a b =>
    refine ⟨a-z,?_⟩
    rw [sub_sub_cancel,sub_sub_sub_cancel_left,N_sub_comm z b]
    ring
  | trans _ _ ih1 ih2 =>
    obtain ⟨w,hw⟩ := ih1 z
    obtain ⟨v,hv⟩ := ih2 w
    exact ⟨v,hv.trans hw⟩

end
end Oct.Lattice
