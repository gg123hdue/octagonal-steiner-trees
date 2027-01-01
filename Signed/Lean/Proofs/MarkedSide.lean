import MarkedProject

/-! One side of a zero seam pays the entire cost. Three distinct
terminal indices are essential here. On a positive-price side the
strict gap forces the projected labels to be injective. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth
variable {V M J : Type} [DecidableEq V] [Fintype M]
  {D C L R : Complex V} {p : V → XY} {z : V}
  {a : Option M → Label L} {b : Option M → Label R}

theorem single_side (many : 2 ≤ Fintype.card M)
    (g : Reserve L p (Fintype.card (Option M))) (k : Reserve R p (Fintype.card (Option M)))
    (x : Label L) (y : Label R)
    (joint : ∀ i, a i = x ∨ b i = y)
    (u v : ℝ)
    (hu : cost L (stamp a) p ≤ u) (hv : cost R (stamp b) p ≤ v)
    (low : 1 ≤ alpha * plain L (stamp a) p + alpha * plain R (stamp b) p)
    (high : u + v ≤ 1) :
    (1 ≤ alpha * plain L (stamp a) p ∧ v ≤ 0 ∧ ∃ i, b i = y) ∨
    (1 ≤ alpha * plain R (stamp b) p ∧ u ≤ 0 ∧ ∃ i, a i = x) := by
  have um := g.safe (stamp a)
  have vm := k.safe (stamp b)
  have ue : cost L (stamp a) p ≤ alpha * plain L (stamp a) p := by linarith
  have ve : cost R (stamp b) p ≤ alpha * plain R (stamp b) p := by linarith
  have card : 2 < (univ : Finset (Option M)).card := by
    rw [card_univ,Fintype.card_option];omega
  obtain ⟨i,j,w,_,_,_,ij,iw,jw⟩ := two_lt_card_iff.mp card
  by_cases pos : 0 < alpha * plain L (stamp a) p
  · have inj := g.injective pos ue
    have top : alpha * plain R (stamp b) p ≤ 0 := by
      by_contra! pos'
      have inj' := k.injective pos' ve
      have a' : ∀ i j, a i = a j → i = j := fun _ _ h => inj h
      have b' : ∀ i j, b i = b j → i = j := fun _ _ h => inj' h
      have ei := joint i
      have ej := joint j
      have ew := joint w
      grind
    refine Or.inl ⟨by linarith,by linarith,?_⟩
    by_contra! no
    exact ij (inj (((joint i).resolve_right (no i)).trans ((joint j).resolve_right (no j)).symm))
  · have pos' : 0 < alpha * plain R (stamp b) p := by linarith
    have inj := k.injective pos' ve
    refine Or.inr ⟨by linarith,by linarith,?_⟩
    by_contra! no
    exact ij (inj (((joint i).resolve_left (no i)).trans ((joint j).resolve_left (no j)).symm))

end Oct.Marked
