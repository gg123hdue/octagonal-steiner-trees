import MarkedSeam
/-!
Cutting does not increase the available mark budget. Each side receives
the image of the original marks, so a crossing creates the joint on
both sides and a missing group is harmless. The split inequality is
applied after taking the bottleneck closure on all the labels.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

theorem split_images {I : Type*} [DecidableEq I] {B : I → I → ℝ}
    (h : MST.Ultra B) (u v : I → I) (z : I)
    (joint : ∀ x, (u x=x ∧ v x=z) ∨ (u x=z ∧ v x=x)) (A : Finset I) :
    MST.mass B A ≤ MST.mass B (A.image u) + MST.mass B (A.image v) := by
  by_cases l : z ∈ A.image u
  · by_cases r : z ∈ A.image v
    · apply le_trans _ (MST.split_le h l r)
      apply MST.mass_mono h
      intro x hx
      rcases joint x with ⟨e,_⟩|⟨_,e⟩
      · exact mem_union_left _ (mem_image.mpr ⟨_,hx,e⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,hx,e⟩)
    · apply le_trans _ (le_add_of_nonneg_left (MST.mass_nonneg h _))
      apply MST.mass_mono h
      intro x hx
      have e := (joint x).resolve_left (fun a => r (mem_image.mpr ⟨x,hx,a.2⟩))
      exact mem_image.mpr ⟨_,hx,e.2⟩
  · apply le_trans _ (le_add_of_nonneg_right (MST.mass_nonneg h _))
    apply MST.mass_mono h
    intro x hx
    have e := (joint x).resolve_right (fun a => l (mem_image.mpr ⟨x,hx,a.1⟩))
    exact mem_image.mpr ⟨_,hx,e.1⟩

variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {L R D : Complex V} {p : V → Plane} {f : Plane → E} {z : V} {m : ℕ} {α : ℝ}

theorem Seam.price (h : Seam L R p z) (g : Solid L p) (k : Solid R p)
    (f : Plane → E) (A : Finset (Label (L ∪ R))) :
    MST.price (wire (L ∪ R) p f) A ≤
      MST.price (wire L p f) (A.image h.leftLabel) +
      MST.price (wire R p f) (A.image h.rightLabel) := by
  have both := h.solid g k
  have a := both.price_le g subset_union_left f (A.image h.leftLabel)
  have b := both.price_le k subset_union_right f (A.image h.rightLabel)
  rw [image_image] at a b
  apply le_trans _ (add_le_add a b)
  apply split_images (MST.bottle_ultra (both.wire_sym f)) _ _ h.joint
  intro i
  by_cases hi : i.val ∈ vertices L
  · left
    simp only [Function.comp_apply,leftLabel,rightLabel,dite_eq_left hi]
    exact ⟨rfl,rfl⟩
  · right
    simp only [Function.comp_apply,leftLabel,rightLabel,dite_eq_right hi]
    exact ⟨rfl,rfl⟩

def Violation (D : Complex V) (p : V → Plane) (f : Plane → E) (α : ℝ) (m : ℕ) : Prop :=
  ∃ A : Finset (Label D), A.card ≤ m ∧ markedS D p A < α * MST.price (wire D p f) A

theorem Seam.violation (h : Seam L R p z) (g : Solid L p) (k : Solid R p)
    (ha : 0 ≤ α) (bad : Violation (L ∪ R) p f α m) :
    Violation L p f α m ∨ Violation R p f α m := by
  obtain ⟨A,n,lt⟩ := bad
  by_contra! no
  have lo := not_lt.mp (fun t => no.1 ⟨A.image h.leftLabel,card_image_le.trans n,t⟩)
  have ro := not_lt.mp (fun t => no.2 ⟨A.image h.rightLabel,card_image_le.trans n,t⟩)
  have price := mul_le_mul_of_nonneg_left (h.price g k f A) ha
  rw [mul_add] at price
  exact (not_le.mpr lt) (price.trans ((add_le_add lo ro).trans (h.steiner g k A)))

theorem SameDisk.violation {E : Type} [PseudoMetricSpace E] {f : Plane → E}
    {B : Complex V} (h : SameDisk D B p) (rail : Rail f)
    (bad : Violation D p f α m) : Violation B p f α m := by
  obtain ⟨A,n,c⟩ := bad
  refine ⟨A.image (rename h.boundary.same),card_image_le.trans n,?_⟩
  rw [h.steiner,h.comparison rail]
  exact c

end Oct.Marked
