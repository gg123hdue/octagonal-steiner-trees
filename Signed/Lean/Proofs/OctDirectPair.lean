import OctDirectEdges
import OctDirectAngle

/-! Pair resolutions by direct variation of a three-edge star. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)

def pairMove : V →ₗ[ℝ] (Fin 3 → V) where
  toFun a := ![-a,-a,a]
  map_add' := by intro x y;funext i;fin_cases i <;>simp [add_comm]
  map_smul' := by intro c x;funext i;fin_cases i <;>simp

theorem unit_of_scaled {x f : V} {a : ℝ} (unit : N x = 1) (p : 0 < a)
    (sat : Polar f ∧ dot f (a • x) = N (a • x)) : Select.Unit x f := by
  refine ⟨unit,sat.1,?_⟩
  have k := sat.2
  have lin : dot f (a • x) = a * dot f x := by simp [dot];ring
  rw [lin,N_smul,abs_of_pos p,unit] at k
  exact mul_left_cancel₀ p.ne' k

theorem pair_test {x y : V} {a b : ℝ} (ux : N x = 1) (uy : N y = 1)
    (pa : 0 < a) (pb : 0 < b)
    (ineq : ∀ z, a+b ≤ N (a • x-z) + N (b • y-z) + N z) :
    Compatible x y := by
  let q : Fin 3 → V := ![a • x,b • y,0]
  have min : ∀ v ∈ LinearMap.range pairMove, mass q ≤ mass (q + v) := by
    rintro v ⟨z,rfl⟩
    simpa [mass,q,pairMove,Fin.sum_univ_succ,N_smul,abs_of_pos pa,abs_of_pos pb,ux,uy,
      sub_eq_add_neg,add_assoc] using ineq z
  obtain ⟨f,good,zero⟩ := equilibrium q _ min
  refine ⟨f 0,f 1,unit_of_scaled ux pa (good 0),unit_of_scaled uy pb (good 1),?_⟩
  have eq : f 0 + f 1 = f 2 := by
    have aux (z : V) := zero _ (LinearMap.mem_range_self pairMove z)
    have k := aux (1,0)
    have l := aux (0,1)
    simp [pairMove,Fin.sum_univ_succ,dot] at k l
    ext <;> simp <;> linarith
  rw [eq]
  exact (good 2).1

theorem star_degree {ι : Type*} {S : Finset ι} (X : ι → V) (l : ι → ℝ)
    (unit : ∀ i ∈ S, N (X i) = 1) (pos : ∀ i ∈ S, 0 < l i)
    (min : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ z, l i + l j ≤ N (l i • X i-z) +
      N (l j • X j-z) + N z) :
    S.card ≤ 4 ∧ (S.card = 4 → ∃ T : V → V, Move T ∧
       (fun i => T (X i)) '' (S : Set ι) = {(1,0),(0,1),(-1,0),(0,-1)}) := by
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) :=
    pair_test (unit i hi) (unit j hj) (pos i hi) (pos j hj) (min i hi j hj ne)
  exact ⟨degree_le_four h,degree_four h⟩

end Oct.Direct
#print axioms Oct.Direct.pair_test
#print axioms Oct.Direct.star_degree
