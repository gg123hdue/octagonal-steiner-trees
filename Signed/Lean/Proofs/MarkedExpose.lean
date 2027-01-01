import MarkedSector

/-!
A linear maximum need not be strict. Break the tie by the independent
determinant coordinate. Coincident labels cause no difficulty, since
a zero developed direction cannot occur in a positive radial turn.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Lattice
open scoped Classical

variable {V : Type*} {U : Finset V} {p : V → Plane} {q : V} {u : ℝ × ℝ}

theorem sq_positive (nz : u ≠ 0) : 0 < sqLen u := by
  by_cases h : u.1 = 0
  · have k : u.2 ≠ 0 := fun e => nz (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero k)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem cross_dot (u : ℝ × ℝ) (x y z : Plane) :
    (dot u x.pt - dot u y.pt) * (det u x.pt - det u z.pt) -
      (det u x.pt - det u y.pt) * (dot u x.pt - dot u z.pt) = sqLen u * turn x y z := by
  simp [turn,dot,det,sqLen]
  ring

theorem turn_balance (u : ℝ × ℝ) (w x y z : Plane) :
    turn w x z * (dot u w.pt - dot u y.pt) =
      turn w x y * (dot u w.pt - dot u z.pt) + turn w y z * (dot u w.pt - dot u x.pt) := by
  simp [turn,dot,det]
  ring

theorem sector_of_max (nz : u ≠ 0)
    (top : ∀ i ∈ U, dot u (p i).pt ≤ dot u (p q).pt)
    (tied : ∀ i ∈ U, dot u (p i).pt = dot u (p q).pt → det u (p i).pt ≤ det u (p q).pt) :
    Sector U p q := by
  have strict (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ U)
      (turning : 0 < turn (p q) (p i) (p j)) : 0 < dot u (p q).pt - dot u (p i).pt := by
    apply sub_pos.mpr
    refine (top _ hi).lt_of_ne ?_
    intro eq
    have rel := cross_dot u (p q) (p i) (p j)
    rw [eq,sub_self,zero_mul] at rel
    have z := mul_nonneg (sub_nonneg.mpr (tied _ hi eq)) (sub_nonneg.mpr (top j hj))
    apply (not_le.mpr (mul_pos (sq_positive nz) turning))
    rw [← rel]
    exact sub_nonpos.mpr z
  intro a ha b hb c hc x y
  have r := mul_nonneg x.le (sub_nonneg.mpr (top _ hc))
  have s := mul_pos y (strict a ha b hb x)
  apply pos_of_mul_pos_left _ (strict b hb c hc y).le
  rw [turn_balance]
  exact add_pos_of_nonneg_of_pos r s

theorem sector_max (p : V → Plane) (ne : U.Nonempty) (nz : u ≠ 0) :
    ∃ q ∈ U, Sector U p q ∧ ∀ i ∈ U, dot u (p i).pt ≤ dot u (p q).pt := by
  obtain ⟨x,hx,mx⟩ := U.exists_max_image (fun i => dot u (p i).pt) ne
  let W := U.filter fun i => dot u (p i).pt = dot u (p x).pt
  have has : W.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨q,hq,best⟩ := W.exists_max_image (fun i => det u (p i).pt) has
  obtain ⟨k,same⟩ := mem_filter.mp hq
  have top : ∀ i ∈ U, dot u (p i).pt ≤ dot u (p q).pt := by rw [same];exact mx
  exact ⟨q,k,sector_of_max nz top (fun i hi eq =>
    best i (mem_filter.mpr ⟨hi,eq.trans same⟩)),top⟩

end Oct.Marked
