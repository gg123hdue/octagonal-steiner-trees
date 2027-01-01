import MotionCore
import Mathlib.Data.Finset.Max

/-! Positive interpolation weights on a bipartite set of noncrossing
chords. Order the two boundary intervals by the same cyclic orientation.
The neighbours of successive vertices on the first side are weakly
decreasing on the other. Consequently an extreme edge always has a leaf. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Motion

variable {V : Type} [DecidableEq V]

def Decreasing (r s : V → ℕ) (E : Finset (V × V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, r e.1 < r f.1 → s f.2 ≤ s e.2

theorem leaf_edge (r s : V → ℕ) (hr : Function.Injective r) (hs : Function.Injective s)
    (E : Finset (V × V)) (ne : E.Nonempty) (hd : Decreasing r s E) :
    ∃ e ∈ E, (∀ f ∈ E.erase e, f.1 ≠ e.1) ∨ (∀ f ∈ E.erase e, f.2 ≠ e.2) := by
  obtain ⟨m,hm,hmin⟩ := E.exists_min_image (fun e => r e.1) ne
  let S := E.filter (fun e => e.1 = m.1)
  have hm' : m ∈ S := Finset.mem_filter.mpr ⟨hm,rfl⟩
  obtain ⟨e,he,hmax⟩ := S.exists_max_image (fun e => s e.2) ⟨_,hm'⟩
  obtain ⟨he,eq⟩ := Finset.mem_filter.mp he
  refine ⟨e,he,?_⟩
  by_cases h : ∀ f ∈ E.erase e, f.1 ≠ e.1
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨f,hf,fe⟩ := h
  obtain ⟨ne',hf⟩ := Finset.mem_erase.mp hf
  have lt : s f.2 < s e.2 := lt_of_le_of_ne
    (hmax f (Finset.mem_filter.mpr ⟨hf,fe.trans eq⟩)) (fun k => ne' (Prod.ext fe (hs k)))
  intro g hg ge
  obtain ⟨ng,hg⟩ := Finset.mem_erase.mp hg
  have hlt : r f.1 < r g.1 := by
    rw [fe,eq]
    exact lt_of_le_of_ne (hmin _ hg) (fun k =>
      ng (Prod.ext ((hr k).symm.trans eq.symm) ge))
  exact lt.not_ge (ge ▸ hd f hf g hg hlt)

/-- Each edge has two strictly positive endpoint coefficients. Assign
positive weights so that the weighted coefficients agree on every edge. -/
theorem positive_weights (r s : V → ℕ) (hr : Function.Injective r)
    (hs : Function.Injective s) (a b : V × V → ℝ)
    (E : Finset (V × V)) (hd : Decreasing r s E)
    (hp : ∀ e ∈ E, 0 < a e ∧ 0 < b e) :
    ∃ u v : V → ℝ, (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      ∀ e ∈ E, u e.1 * a e = v e.2 * b e := by
  rcases E.eq_empty_or_nonempty with h|h
  · exact ⟨fun _ => 1, fun _ => 1, fun _ => zero_lt_one, fun _ => zero_lt_one, by simp [h]⟩
  obtain ⟨e,he,leaf⟩ := leaf_edge r s hr hs E h hd
  have sub := Finset.erase_subset e E
  obtain ⟨u,v,hu,hv,hc⟩ := positive_weights r s hr hs a b (E.erase e)
    (fun i hi j hj => hd i (sub hi) j (sub hj)) (fun i hi => hp i (sub hi))
  obtain ⟨ha,hb⟩ := hp e he
  rcases leaf with left | right
  · refine ⟨Function.update u e.1 (v e.2 * b e / a e),v,?_,hv,?_⟩
    · intro i
      by_cases eq : i = e.1
      · rw [eq, Function.update_self]
        exact div_pos (mul_pos (hv _) hb) ha
      · rw [Function.update_of_ne eq]
        exact hu i
    · intro f hf
      by_cases h : f = e
      · rw [h,Function.update_self,div_mul_cancel₀ _ ha.ne']
      · have k := Finset.mem_erase.mpr ⟨h,hf⟩
        rw [Function.update_of_ne (left f k)]
        exact hc _ k
  · refine ⟨u,Function.update v e.2 (u e.1 * a e / b e),hu,?_,?_⟩
    · intro i
      by_cases eq : i = e.2
      · rw [eq,Function.update_self]
        exact div_pos (mul_pos (hu _) ha) hb
      · rw [Function.update_of_ne eq]
        exact hv i
    · intro f hf
      by_cases h : f = e
      · rw [h,Function.update_self,div_mul_cancel₀ _ hb.ne']
      · have k := Finset.mem_erase.mpr ⟨h,hf⟩
        rw [Function.update_of_ne (right f k)]
        exact hc _ k
termination_by E.card
decreasing_by exact Finset.card_erase_lt_of_mem he

end Oct.Motion
