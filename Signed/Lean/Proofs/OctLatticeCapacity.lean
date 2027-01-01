import OctLatticeFan
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-!
Translation of the directed all-subsets bound into the unordered scaled capacity.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- We keep the directed pressure coefficients before symmetrization. -/
structure Charges (ι : Type*) [DecidableEq ι] where
  z : ι × ι → ℝ
  nonneg : ∀ e, 0 ≤ z e
  diagonal : ∀ x, z (x,x) = 0
  forest : ∀ U : Finset ι, (∑ e ∈ U ×ˢ U, z e) ≤ ((7+r)/10) * ((U.card-1 : ℕ):ℝ)

namespace Charges
variable (P : Charges ι) (key : ℕ → ι)

def y (i j : ι) : ℝ := P.z (i,j) + P.z (j,i)
def scaled (i j : ℕ) : ℝ := 40 * P.y (key i) (key j)

theorem symmetric (i j : ℕ) : P.scaled key i j = P.scaled key j i := by
  simp only [scaled,y,add_comm]

theorem positive (i j : ℕ) : 0 ≤ P.scaled key i j :=
  mul_nonneg (by norm_num) (add_nonneg (P.nonneg _) (P.nonneg _))

theorem column_eq (i : ℕ) {xs : List ℕ} (hn : (xs.map key).Nodup) :
    Bridge.column (P.scaled key) i xs =
      40 * ∑ j ∈ (xs.map key).toFinset, P.y (key i) j := by
  induction xs with
  | nil => simp [Bridge.column]
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    rw [Bridge.column,ih hn.2,List.map_cons,List.toFinset_cons,
      sum_insert (by simpa using hn.1),mul_add]
    rfl

theorem expand {i : ι} {U : Finset ι} (hi : i ∉ U) :
    (∑ e ∈ insert i U ×ˢ insert i U, P.z e) =
      (∑ j ∈ U, P.y i j) + ∑ e ∈ U ×ˢ U, P.z e := by
  simp only [sum_product,sum_insert hi,P.diagonal,zero_add,y,sum_add_distrib]
  ring

theorem pairs_eq {xs : List ℕ} (hn : (xs.map key).Nodup) :
    Bridge.pairs (P.scaled key) xs =
      40 * ∑ e ∈ (xs.map key).toFinset ×ˢ (xs.map key).toFinset, P.z e := by
  induction xs with
  | nil => simp [Bridge.pairs]
  | cons x xs ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    rw [Bridge.pairs,P.column_eq key x hn.2,ih hn.2,List.map_cons,List.toFinset_cons,
      P.expand (by simpa using hn.1),mul_add]

theorem cap {m : ℕ}
    (hk : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → key i = key j → i = j) :
    Bridge.Cap r m (P.scaled key) := by
  refine ⟨P.positive key,?_⟩
  intro xs nd valid
  have hn : (xs.map key).Nodup := nd.map_on (fun i hi j hj =>
    hk i j (valid i hi).1 (valid i hi).2 (valid j hj).1 (valid j hj).2)
  rw [P.pairs_eq key hn]
  have h := P.forest (xs.map key).toFinset
  rw [List.toFinset_card_of_nodup hn,List.length_map] at h
  linarith only [h]

end Charges

end
end Oct.Lattice
