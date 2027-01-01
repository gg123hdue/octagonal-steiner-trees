import OctLatticeBearing
import OctLatticeFan

/-!
The exact Euclidean angular sum of any listed fan, allowing arbitrarily many turns.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Bridge
open Disk (sect)

inductive Swept (v : ℕ → ℝ × ℝ) : ℕ → List ℕ → ℕ → ℝ → Prop
  | nil (a : ℕ) : Swept v a [] a 0
  | add {a b c : ℕ} {l : List ℕ} {s t : ℝ} :
      Corner (v a) (v b) s → Swept v b l c t → Swept v a (b::l) c (s+t)

variable {M : Mesh r} {v : ℕ → ℝ × ℝ} {k i a b x y : ℕ}

def FanSectors (M : Mesh r) (k i : ℕ) (v : ℕ → ℝ × ℝ) :=
  ∀ a ∈ M.star i, InSector (sect k (M.code i a)) (v a)

def eps (M : Mesh r) (k i : ℕ) (v : ℕ → ℝ × ℝ) (a : ℕ) :=
  fraction (sect k (M.code i a)) (v a)

theorem width_bound (n : ℕ) : 1 ≤ width n ∧ width n ≤ 2 := by
  unfold width
  split <;> omega

theorem next_sector (h : successive (M.star i) a b) (k : ℕ) :
    (sect k (M.code i a) + width (M.code i a))%8 = sect k (M.code i b) := by
  have he := (stepCount k _ (M.range i a)).2
  rw [← M.nextRay h,Nat.mod_eq_of_lt (sect_lt k (M.code i b))] at he
  exact he

theorem FanSectors.adjacent (g : FanSectors M k i v)
    (h : successive (M.star i) a b) :
    Corner (v a) (v b) ((width (M.code i a):ℝ) + eps M k i v b - eps M k i v a) := by
  have e := next_sector h k
  obtain ⟨l,q,h⟩ := h
  exact sector_corner (g a (by rw [h]; simp)) (g b (by rw [h]; simp))
    (width_bound _).1 (width_bound _).2 e

/-- Summing the actual angles of any contiguous run of triangles retains
all full turns. Only the first and last fractional positions survive. -/
theorem FanSectors.swept (g : FanSectors M k i v)
    {l q p t : List ℕ} (occ : M.star i = p ++ (x::l) ++ q) (endPt : x::l = t++[y]) :
    Swept v x l y ((sweep (M.code i x) l.length:ℝ) + eps M k i v y - eps M k i v x) := by
  induction l generalizing p t x with
  | nil =>
    cases t with
    | nil =>
      have e := (List.cons.inj endPt).1
      subst y
      simp only [List.length_nil,sweep,Nat.cast_zero,zero_add,sub_self]
      exact .nil x
    | cons a t =>
      have he := congrArg List.length endPt
      simp at he
  | cons z l ih =>
    cases t with
    | nil => simp at endPt
    | cons a t =>
      have h : successive (M.star i) x z := ⟨p,l++q,by rw [occ]; simp⟩
      have h' : M.star i = (p++[x]) ++ (z::l) ++ q := by rw [occ]; simp
      have hr := ih h' (List.cons.inj endPt).2
      have hu := Swept.add (g.adjacent h) hr
      rw [List.length_cons,sweep,← M.nextRay h,Nat.cast_add]
      convert hu using 1
      ring

end
end Oct.Lattice
