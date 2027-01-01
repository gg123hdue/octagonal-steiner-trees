import OctLatticeConvex

/-!
Half-spaces and barycentric identities in the comparison polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Finset Marked

namespace Wind

variable {V : Type} [DecidableEq V] {a b : Finset V}
    {n : V → ℕ} {w z : V → ℝ} {i j k : V} {D : Complex V}

def project (n : V → ℕ) (a : Finset V) (w : V → ℝ) := ∑ i ∈ a, w i • mark (n i)
def side (n : V → ℕ) (i j : V) := mark (n j)-mark (n i)
def compare (L : Listing D) (x : Point D) := project L.index (vertices D) x.val

omit [DecidableEq V] in
theorem project_subset (n : V → ℕ) (h : a ⊆ b) (u : w ∈ simplex a) :
    project n a w = project n b w :=
  sum_subset h (fun i _ hi => by rw [u.2.1 i hi,zero_smul])

theorem compare_vertex (L : Listing D) (i : Label D) :
    compare L (asPoint D i) = mark (L.index i.val) := by
  simp [compare,project,asPoint,dirac,ite_smul,i.property]

theorem compare_face (L : Listing D) {t : Face D} {x : Point D}
    (h : x ∈ panel D t) : compare L x = project L.index t.val x.val :=
  (project_subset _ (in_vertices t.property) h).symm

theorem det_sum (x : Vec) (f : V → Vec) (a : Finset V) :
    det x (∑ i ∈ a, f i) = ∑ i ∈ a, det x (f i) := by
  induction a using Finset.induction_on with
  | empty => simp [det]
  | @insert i a hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp [det];ring

theorem project_det (x y : Vec) (n : V → ℕ) (u : w ∈ simplex a) :
    det x (project n a w-y) = ∑ i ∈ a, w i * det x (mark (n i)-y) := by
  have eq : project n a w-y = ∑ i ∈ a, w i • (mark (n i)-y) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,u.2.2,one_smul,project]
  rw [eq,det_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp [det]; ring

theorem corner_height (u : w ∈ simplex {i,j,k})
    (n : V → ℕ) :
    det (side n j k) (project n {i,j,k} w-mark (n j)) =
      w i * det (side n j k) (side n j i) := by
  rw [project_det _ _ _ u,sum_eq_single_of_mem i (by simp)]
  · rfl
  intro m hm ne
  simp [ne] at hm
  rcases hm with rfl|rfl
  · simp [det]
  rw [show det (side n j m) (mark (n m)-mark (n j)) = 0 from
    (show det (side n j m) (side n j m) = 0 by unfold det;ring),mul_zero]

theorem injective_face (size : a.card = 3)
    (inj : ∀ x ∈ a, ∀ y ∈ a, n x = n y → x=y)
    (u : w ∈ simplex a) (v : z ∈ simplex a)
    (e : project n a w = project n a z) : w = z := by
  funext i
  by_cases hi : i ∈ a
  · have h : (a.erase i).card = 2 := by rw [card_erase_of_mem hi,size]
    obtain ⟨j,k,_,he⟩ := card_eq_two.mp h
    have g : a = {i,j,k} := by rw [← he,insert_erase hi]
    subst a
    have ij : n i ≠ n j := fun eq => (three_distinct size rfl).1 (inj _ (by simp) _ (by simp) eq)
    have ik : n i ≠ n k := fun eq => (three_distinct size rfl).2.1 (inj _ (by simp) _ (by simp) eq)
    have jk : n j ≠ n k := fun eq => (three_distinct size rfl).2.2 (inj _ (by simp) _ (by simp) eq)
    have neq : det (side n j k) (side n j i) ≠ 0 := distinct_det jk ik.symm ij
    apply mul_right_cancel₀ neq
    rw [← corner_height u,← corner_height v,e]
  rw [u.2.1 i hi,v.2.1 i hi]

end Wind

end
end Oct.Lattice
