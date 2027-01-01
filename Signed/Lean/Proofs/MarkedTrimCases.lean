import MarkedTrim

/-!
The retained space is connected. A violation there would give one on
a strictly smaller polygon or a segment, without increasing the budget.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {E : Type} [PseudoMetricSpace E]
  {p : V → Plane} {q : V} {f : Plane → E} {α : ℝ} {m : ℕ}

theorem trim_cases (D : Complex V) {a b : V} (g : Polygon D) (pos : Positive D p)
    (r : Ray D p q a b) (rim : Rim D {q,a}) (nn : 0 ≤ α) :
    Solid (trim D q) p ∧ (Violation (trim D q) p f α m → Smaller D p f α m) := by
  obtain ⟨L,R,k⟩ := g.fork r.face rim
  obtain ⟨qa,qb,ab⟩ := turn_ne p r.area
  rw [k.trim_eq qa qb]
  have s := k.right.piece (by simp [ab]) k.sub.2 (pos.valid g)
  obtain ⟨h1,h2⟩ := k.right.both
  have solid := h1.solid h2 s.solid
  have block : Violation (insert {a,b} R) p f α m → Smaller D p f α m :=
    fun bad => ⟨_,s,k.swap.shorter qb,h2.violation h1 solid nn bad⟩
  by_cases n : L=∅
  · rw [n,show trim (∅ : Complex V) q = ∅ by simp [trim],empty_union]
    exact ⟨solid,block⟩
  obtain ⟨gl,pl,rim',c,u⟩ := k.tail g r pos n
  obtain ⟨ok,smaller⟩ := trim_cases L gl pl u rim' nn
  have seam := k.trim_seam p qb n
  refine ⟨seam.solid ok solid,?_⟩
  intro bad
  rcases seam.violation ok solid nn bad with l|t
  · obtain ⟨B,h,cost,v⟩ := smaller l
    exact ⟨B,h,cost.trans (k.smaller_left ab),v⟩
  · exact block t
termination_by (vertices D).card
decreasing_by exact k.smaller_left ab

end Oct.Marked
