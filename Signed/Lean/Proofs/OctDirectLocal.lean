import OctDirectShape

/-! Local minima of the Euclidean cost on a fixed primary face
are absolute minima on that face. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Finset
open scoped Classical
variable {M J : Type} (t : Skeleton M J)
local notation "V" => (ℝ × ℝ)

theorem eucl_triangle (x y : V) :
    Eucl (x+y) ≤ Eucl x + Eucl y := by
  have hc : dot x y ≤ Eucl x * Eucl y := by
    have hs : (dot x y)^2 ≤ (Eucl x * Eucl y)^2 := by
      rw [mul_pow, Eucl_sq, Eucl_sq, ← det_sq]
      linarith [sq_nonneg (det x y)]
    nlinarith [mul_nonneg (Eucl_nonneg x) (Eucl_nonneg y)]
  have he : sqLen (x+y) = sqLen x + sqLen y + 2*dot x y := by
    simp [sqLen,dot]; ring
  have hl : Eucl (x+y)^2 ≤ (Eucl x + Eucl y)^2 := by
    rw [Eucl_sq, he, add_sq, Eucl_sq, Eucl_sq]
    linarith
  nlinarith [Eucl_nonneg x, Eucl_nonneg y]


variable [Fintype M] [Fintype J]

def Minor (z : M ⊕ J → V) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ m : J → V, (∀ j, N (m j) < ε) →
    mass (z+t.motions m) = mass z →
    spend Eucl z ≤ spend Eucl (z+t.motions m)

theorem spend_convex {ι : Type} [Fintype ι] {H : V → ℝ}
    (triangle : ∀ x y, H (x+y) ≤ H x + H y) (scale : ∀ a x, H (a • x) = |a| * H x)
    (z y : ι → V) {c : ℝ} (left : 0 ≤ c) (right : c ≤ 1) :
    spend H (z + c • y) ≤ (1-c) * spend H z + c * spend H (z+y) := by
  unfold spend
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply]
  have he : z i + c • y i = (1-c) • z i + c • (z i+y i) := by module
  rw [he]
  simpa only [scale,abs_of_nonneg left,abs_of_nonneg (sub_nonneg.mpr right)]
    using triangle ((1-c) • z i) (c • (z i+y i))

theorem local_to_global {z : M ⊕ J → V}
    (minim : ∀ m, mass z ≤ mass (z + t.motions m))
    (minor : t.Minor z) : t.LeastChords z := by
  obtain ⟨ε,ep,h⟩ := minor
  intro m tie
  let c := ε / (ε + mass m)
  have d := add_pos_of_pos_of_nonneg ep (mass_nonneg m)
  have cp : 0 < c := div_pos ep d
  have cq : c ≤ 1 := (div_le_one d).mpr (le_add_of_nonneg_right (mass_nonneg m))
  have small (j) : N ((c • m) j) < ε := by
    have hk : N (m j) ≤ mass m :=
      Finset.single_le_sum (f:=fun j => N (m j))
        (fun i _ => (Eucl_nonneg _).trans (Eucl_le_N _)) (mem_univ _)
    rw [Pi.smul_apply,N_smul,abs_of_pos cp]
    refine (mul_le_mul_of_nonneg_left hk cp.le).trans_lt ?_
    have hh : c * (ε + mass m) = ε := div_mul_cancel₀ _ d.ne'
    nlinarith only [hh,mul_pos cp ep]
  have equal : mass (z+t.motions (c • m)) = mass z := by
    refine le_antisymm ?_ (minim _)
    rw [map_smul]
    have low := spend_convex N_add_le N_smul z (t.motions m) cp.le cq
    change mass _ ≤ (1-c) * mass z + c * mass (z+t.motions m) at low
    rw [tie] at low
    linarith only [low]
  have low := spend_convex eucl_triangle Eucl_smul z (t.motions m) cp.le cq
  have hi := h _ small equal
  rw [map_smul] at hi
  apply le_of_mul_le_mul_left _ cp
  linarith only [low,hi]

end Oct.Arbor.Skeleton
