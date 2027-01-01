import MarkedTracks
import OctConstant
import OctMargin

/-! The strict gap below m persists for the auxiliary complexes created
by fan deletion. Only the original valid-disk inequality and the
smaller-cardinality gap are needed. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Extremal Oct.Margin
variable {V : Type} [DecidableEq V] {D B : Complex V} {p : V → XY} {m : ℕ}

def Tested (D : Complex V) (p : V → XY) : Prop :=
  ∀ {β : ℝ} {k : ℕ}, 0 ≤ β → Violation D (dev p) id β k →
    ∃ B, Piece B (dev p) ∧ Violation B (dev p) id β k

structure Reserve (D : Complex V) (p : V → XY) (m : ℕ) : Prop where
  solid : Solid D (dev p)
  safe : ∀ s, alpha * plain D s p ≤ cost D s p
  gap : ∀ s, 0 < alpha * plain D s p → cost D s p ≤ alpha * plain D s p → m ≤ s.card

theorem Piece.tested (w : Piece D (dev p)) : Tested D p :=
  fun _ h => ⟨_,w,h⟩

theorem Tested.cover (w : Tested B p) (g : Solid B (dev p)) (x : Covers D B)
    (y : Covers B D) : Tested D p :=
  fun nn bad => w nn (y.violation x (x.solid y g) nn bad)

theorem tested_trim (g : Polygon D) (h : Positive D (dev p)) {q a b : V}
    (r : Ray D (dev p) q a b) (rim : Rim D {q,a}) : Tested (trim D q) p := by
  intro β k nn bad
  obtain ⟨C,c,_,e⟩ := (trim_cases D g h r rim nn).2 bad
  exact ⟨C,c,e⟩

theorem Tested.lower (w : Tested D p) {β : ℝ} {k : ℕ} (nn : 0 ≤ β) (lo : β ≤ 1)
    (disks : ∀ {C : Complex V} {u : Finset (Label C)},
      Polygon C → Valid C (dev p) → u.card ≤ k → β * plain C u p ≤ cost C u p)
    {s : Finset (Label D)} (n : s.card ≤ k) : β * plain D s p ≤ cost D s p := by
  by_contra! bad
  obtain ⟨C,pc,z⟩ := w (k:=k) nn ⟨s,n,bad⟩
  have a := pc.polygon z nn (fun _ _ => mul_le_of_le_one_left dist_nonneg lo)
  obtain ⟨u,hu,lt⟩ := z
  exact lt.not_ge (disks a.1 a.2 hu)

theorem Tested.reserve (w : Tested D p) (g : Solid D (dev p)) (margin : Gap (m-1)) :
    Reserve D p m := by
  refine ⟨g,fun s => w.lower alpha_pos.le alpha_lt_one.le
    (fun h v _ => marked_disk h v _) (le_refl s.card),?_⟩
  intro s pos ge
  by_contra! smaller
  obtain ⟨b,gt,gap⟩ := margin
  have test (B : Complex V) (u : Finset (Label B)) (h : Polygon B)
      (v : Valid B (dev p)) (n : u.card ≤ m-1) :
      min b 1 * plain B u p ≤ cost B u p :=
    (mul_le_mul_of_nonneg_right (min_le_left b 1)
      (MST.mass_nonneg (plain_ultra h p) _)).trans (gap h v n)
  have bigger := lt_min gt alpha_lt_one
  have safe := w.lower (alpha_pos.trans bigger).le (min_le_right _ _)
    (k:=m-1) (fun h v n => test _ _ h v n) (s:=s) (by omega)
  exact (mul_lt_mul_of_pos_right bigger (pos_of_mul_pos_right pos alpha_pos.le)).not_ge
    (safe.trans ge)

theorem Piece.reserve (w : Piece D (dev p)) (margin : Gap (m-1)) : Reserve D p m :=
  Tested.reserve w.tested w.solid margin

end Oct.Marked
