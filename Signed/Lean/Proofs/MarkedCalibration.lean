import MarkedFan

/-!
Dual calibration along a chain with right or straight turns. No angular
coordinate is needed. A determinant identity supplies a positive relation
between edge vectors, and the same identity handles the vanishing-turn case.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Lattice

def Advance (a b : Plane) (φ : ℝ × ℝ) : Prop :=
  Polar φ ∧ dot φ (b.pt-a.pt) = dist a b

theorem advance_exists (a b : Plane) : ∃ φ, Advance a b φ := by
  obtain ⟨φ,h,k⟩ := norming (b.pt-a.pt)
  exact ⟨φ,h,by rw [dist_comm,Plane.dist_def];exact k⟩

theorem dot_scale (φ x : ℝ × ℝ) (t : ℝ) :
    dot φ (t • x) = t * dot φ x := by
  simp [dot]
  ring

theorem turn_relation (q a b c : Plane) :
    (-turn a b c) • (q.pt-b.pt) =
      turn q b c • (b.pt-a.pt) - turn q a b • (c.pt-b.pt) := by
  apply Prod.ext <;> simp [turn,det] <;> ring

variable {q a b c : Plane} {φ ψ : ℝ × ℝ}

theorem Advance.bound (h : Advance a b φ) (x y : Plane) :
    dot φ (x.pt-y.pt) ≤ dist x y := h.1 _

theorem Advance.straight (h : Advance b c ψ) (l : 0 < turn q a b) (r : 0 < turn q b c)
    (z : turn a b c = 0) : Advance a b ψ := by
  have e := turn_relation q a b c
  rw [z,neg_zero,zero_smul,eq_comm,sub_eq_zero] at e
  refine ⟨h.1,?_⟩
  apply mul_left_cancel₀ r.ne'
  rw [← dot_scale,e,dot_scale,h.2,dist_comm b c,dist_comm a b,Plane.dist_def,Plane.dist_def]
  have f := congrArg N e
  rw [N_smul,N_smul,abs_of_pos l,abs_of_pos r] at f
  exact f.symm

theorem Advance.backward (h : Advance b c ψ) (l : 0 < turn q a b) (r : 0 < turn q b c)
    (z : turn a b c ≤ 0) :
    ∃ φ, Advance a b φ ∧ dot ψ (q.pt-b.pt) ≤ dot φ (q.pt-b.pt) := by
  rcases z.eq_or_lt with k|k
  · exact ⟨ψ,h.straight l r k,le_rfl⟩
  obtain ⟨φ,f⟩ := advance_exists a b
  refine ⟨φ,f,?_⟩
  apply le_of_mul_le_mul_left _ (neg_pos.mpr k)
  rw [← dot_scale,← dot_scale,turn_relation,dot_sub,dot_sub,
    dot_scale,dot_scale,dot_scale,dot_scale,h.2,f.2]
  exact sub_le_sub (mul_le_mul_of_nonneg_left ((h.bound b a).trans_eq (dist_comm _ _)) r.le)
    (mul_le_mul_of_nonneg_left ((f.bound c b).trans_eq (dist_comm _ _)) l.le)

theorem Advance.compare (h : Advance a b φ) {x y : Plane} {s : ℝ}
    (sup : dot ψ (q.pt-b.pt) ≤ dot φ (q.pt-b.pt))
    (nn : 0 ≤ s) (atSpoke : x.pt-b.pt = s • (q.pt-b.pt)) :
    dist a b + dot φ (a.pt-y.pt) ≤ dot ψ (b.pt-x.pt) + dist x y := by
  have t : dot ψ (x.pt-b.pt) ≤ dot φ (x.pt-b.pt) := by
    rw [atSpoke,dot_scale,dot_scale]
    exact mul_le_mul_of_nonneg_left sup nn
  have w := h.bound x y
  have v := h.2
  simp only [dot_sub] at t w v ⊢
  linarith

end Oct.Marked
