import OctLatticeWeights
import OctIncidence

/-!
Geometric leaf displacements recovered from actual incidences.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Finset
variable {ι J X H : Type*} [Fintype H] [DecidableEq H] [DecidableEq X]
    {m : ι → X} {A : Pressure.Arms X H} {x : X → ℝ × ℝ}

omit [DecidableEq H] in
theorem out_difference {i j : X} {e : H} (hi : e ∈ A.star i) (hj : e ∈ A.star j)
    (hne : i ≠ j) : A.out i (A.diff x) e = x j - x i := by
  have he := (mem_filter.mp hi).2
  have hf := (mem_filter.mp hj).2
  unfold Pressure.Arms.out Pressure.Arms.diff
  rcases he with h|h <;> rcases hf with g|g
  · exact (hne (h.trans g.symm)).elim
  · rw [ite_eq_left h,h,g]
  · rw [ite_eq_right (fun a => hne (a.trans g.symm)),h,g,neg_sub]
  · exact (hne (h.trans g.symm)).elim

def leafVector (P : Pressure.Pure A m x J) (i : ι) :=
  x (P.j (P.tip i)) - x (m i)

def leafSign (P : Pressure.Pure A m x J) (i : ι) := !(P.sign (P.tip i))

theorem leaf_ray (P : Pressure.Pure A m x J) (i : ι) :
    ∃ l : ℝ, 0 < l ∧ leafVector P i = l • signed (leafSign P i) (pureRay (P.colour i)) := by
  obtain ⟨l,hl,he⟩ := P.ray (P.tip i) (P.colour i)
  have h := P.edge_in (P.tip i) (P.colour i)
  have h' : P.edge (P.tip i) (P.colour i) ∈ A.star (m i) := by rw [P.leaves]; simp
  rw [out_difference h h' (P.alone _ _).symm] at he
  exact ⟨l,hl,by rw [leafVector,leafSign,signed_flip,smul_neg,← he,neg_sub]⟩

namespace Rim
variable {E : ι → ι → Prop} {v : ι} {p : ι → ℝ × ℝ}
    {c : Chart E p v} (R : Rim c) (P : Pressure.Pure A m x J)

/-- The occupied real triangle of each fan, with its full prefix. The
sign and the colour of the ray are derived from the incident leaf arm. -/
structure Entrance where
  pre : ℕ → List ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  post : ℕ → List ℕ
  hit : ∀ i, 1 ≤ i → i ≤ R.m → R.star i = pre i ++ a i :: b i :: post i
  cone : ∀ i, 1 ≤ i → i ≤ R.m →
    Between (R.point (a i)-R.point i) (reflect c.reversed (leafVector P (R.key i)))
      (R.point (b i)-R.point i)

def routes (h : R.Entrance P) : R.Routes where
  ray i := reflect c.reversed (leafVector P (R.key i))
  sign i := leafSign P (R.key i)
  colour i := swapIndex c.reversed (P.colour (R.key i))
  pre := h.pre
  a := h.a
  b := h.b
  post := h.post
  hit := h.hit
  cone := h.cone
  shape := by
    intro i _ _
    obtain ⟨l,hl,he⟩ := leaf_ray P (R.key i)
    exact ⟨l,hl,by rw [he,reflect_smul,reflect_pure]⟩

end Rim

end
end Oct.Lattice
