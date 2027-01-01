import OctSwitchShape
import OctSwitchTable

/-! Pull a covering back one frame at a time. Overlaps of size two force
the fixed pair and then one of the two six-site bridges. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Oct.Switch
open Finset
open scoped Classical

theorem Shape.through_mem {S : Finset Grid} (h : Shape S) {i : Grid} (m : i ∈ S) :
    S ∈ through i := by
  obtain ⟨x,y,rfl|rfl⟩ := h
  · simp only [rect,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [through]
  simp only [tilt,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [through]

def back (i : Grid) : Grid := (i.1+i.2-6,4-i.2)
theorem back_step (i : Grid) : back (τ i) = i := by
  simp only [back,τ,Prod.ext_iff];omega
theorem step_back (i : Grid) : τ (back i) = i := by
  simp only [back,τ,Prod.ext_iff];omega
theorem pull_shape {S : Finset Grid} (h : Shape S) : Shape (S.image back) := by
  obtain ⟨x,y,rfl|rfl⟩ := h
  · refine ⟨x+y-4,2-y,.inr ?_⟩
    ext i
    simp only [rect,tilt,image_insert,image_singleton,mem_insert,mem_singleton,back]
    grind
  refine ⟨x+y-6,2-y,.inl ?_⟩
  ext i
  simp only [rect,tilt,image_insert,image_singleton,mem_insert,mem_singleton,back]
  grind

structure Frame (k : ℕ) (F : Finset Grid → Prop) : Prop where
  cover : ∀ i ∈ board k, ∃ S, F S ∧ i ∈ S
  good : ∀ S, F S → Shape S ∧ Fits S
  apart : ∀ S U, F S → F U → S = U ∨ (S ∩ U).card ≤ 1

variable {F : Finset Grid → Prop} {k : ℕ}

theorem Frame.next (h : Frame (k+1) F) : Frame k (fun S => F (S.image τ)) := by
  constructor
  · intro i m
    obtain ⟨S,hs,hi⟩ := h.cover (τ i) (by rw [board];exact mem_union_right _ (mem_image_of_mem _ m))
    refine ⟨S.image back,?_,?_⟩
    · rw [image_image,show τ ∘ back = id from funext step_back,image_id]
      exact hs
    simpa only [back_step] using mem_image_of_mem back hi
  · intro S hs
    have g := h.good _ hs
    have p := pull_shape g.1
    rw [image_image,show back ∘ τ = id from funext back_step,image_id] at p
    exact ⟨p,fun i m => (fits_step _).mp (g.2 _ (mem_image_of_mem _ m))⟩
  intro S U hs hu
  have d := h.apart _ _ hs hu
  rw [(lift_inj τ_inj).eq_iff,← image_inter _ _ τ_inj,card_image_of_injective _ τ_inj] at d
  exact d

theorem Frame.local_options (h : Frame k F) {i : Grid} (m : i ∈ board k) :
    ∃ S ∈ through i, F S ∧ Fits S := by
  obtain ⟨S,hs,hi⟩ := h.cover _ m
  exact ⟨_,(h.good _ hs).1.through_mem hi,hs,(h.good _ hs).2⟩

theorem Frame.forced (h : Frame k F) : F (rect 0 2) ∧ F (rect 1 0) := by
  obtain ⟨S,ms,fs,gs⟩ := h.local_options (pair_sub k (show (0,3) ∈ pair by decide))
  obtain ⟨U,mu,fu,gu⟩ := h.local_options (pair_sub k (show (2,1) ∈ pair by decide))
  have e := h.apart S U fs fu
  rcases table_A S ms gs with rfl|rfl <;> rcases table_B U mu gu with rfl|rfl
  · exact ⟨fs,fu⟩
  all_goals exact absurd e (by decide)

theorem Frame.connection (h : Frame (k+1) F) : ∃ b, F (bridge b) := by
  have m : (3,2) ∈ board (k+1) := by
    rw [board];exact mem_union_left _ (by decide)
  obtain ⟨S,ms,fs,gs⟩ := h.local_options m
  rcases table_M S ms gs with rfl|rfl|rfl|rfl
  · exact ⟨false,fs⟩
  · exact ⟨true,fs⟩
  · have e := h.apart _ _ fs h.forced.1
    exact absurd e (by decide)
  have e := h.apart _ _ fs h.next.forced.2
  exact absurd e (by decide)

theorem Frame.pattern_subset (h : Frame k F) : ∃ l : List Bool, l.length = k ∧ ∀ S ∈ names l, F S := by
  induction k generalizing F with
  | zero =>
    refine ⟨[],rfl,?_⟩
    simp only [names,mem_insert,mem_singleton]
    exact fun _ m => m.elim (fun e => e.symm ▸ h.forced.1) (fun e => e.symm ▸ h.forced.2)
  | succ k ih =>
    obtain ⟨b,hb⟩ := h.connection
    obtain ⟨l,len,sub⟩ := ih h.next
    refine ⟨b::l,by simp [len],?_⟩
    intro S m
    rw [names,mem_union] at m
    rcases m with m|m
    · simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact h.forced.1
      · exact h.forced.2
      exact hb
    obtain ⟨U,hu,rfl⟩ := mem_image.mp m
    exact sub _ hu

end Oct.Switch
#print axioms Oct.Switch.Frame.pattern_subset
