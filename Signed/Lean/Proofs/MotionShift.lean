import MarkedSteiner
import Mathlib.Tactic.LinearCombination

/-! Translate every terminal by the same displacement (t,t²), retaining
all old vertices and attaching a pendant edge to each translated terminal.
For small positive t, the new leaves meet no part of the old network.
The entire terminal distance matrix stays exactly constant. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.PlaneLift

def shift (t : ℝ) (x : Plane) : Plane := ⟨(t,t^2) + x.pt⟩

theorem shifted_dist (t : ℝ) (x y : Plane) :
    dist (shift t x) (shift t y) = dist x y := Plane.translated _ _ _

theorem shift_inj (t : ℝ) : Function.Injective (shift t) :=
  fun x y h => dist_eq_zero.mp (by rw [← shifted_dist t,h,dist_self])

theorem shift_move (t : ℝ) (x : Plane) :
    dist x (shift t x) = N (t,t^2) := by
  rw [dist_comm,Plane.dist_def]
  simp only [shift,add_sub_cancel_right]

theorem shift_cost : Tendsto (fun t : ℝ => N (t,t^2)) (𝓝[>] 0) (𝓝 0) := by
  have c : Continuous (fun t : ℝ => N (t,t^2)) := by unfold N; fun_prop
  simpa [N] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

theorem avoid_equation (a b c : ℝ) (nz : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a*t+b*t^2 ≠ c := by
  by_cases h : c = 0
  · subst c
    have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), a+b*t ≠ 0 := by
      by_cases e : a = 0
      · subst a
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [zero_add]
        exact mul_ne_zero (nz.resolve_left (not_not.mpr rfl)) (ne_of_gt ht)
      have k : Continuous (fun t : ℝ => a+b*t) := by fun_prop
      exact (k.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually_ne (by simpa)
    filter_upwards [hne,self_mem_nhdsWithin] with t h ht
    rw [show a*t+b*t^2 = (a+b*t)*t by ring]
    exact mul_ne_zero h (ne_of_gt ht)
  have k : Continuous (fun t : ℝ => a*t+b*t^2) := by fun_prop
  exact (k.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually_ne (by simpa using Ne.symm h)

theorem avoid_old (x y z : Plane) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, line x y s ≠ shift t z := by
  by_cases h : y.pt.1 - x.pt.1 = 0
  · filter_upwards [avoid_equation 1 0 (x.pt.1-z.pt.1) (Or.inl one_ne_zero)] with t ht s e
    have ex := congrArg (fun p : Plane => p.pt.1) e
    simp only [line,shift,Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_sub,h,mul_zero] at ex
    exact ht (by linarith)
  filter_upwards [avoid_equation (y.pt.2-x.pt.2) (-(y.pt.1-x.pt.1))
    ((y.pt.2-x.pt.2)*(x.pt.1-z.pt.1)-(y.pt.1-x.pt.1)*(x.pt.2-z.pt.2))
    (Or.inr (neg_ne_zero.mpr h))] with t ht s e
  have ex := congrArg (fun p : Plane => p.pt.1) e
  have ey := congrArg (fun p : Plane => p.pt.2) e
  simp [line,shift] at ex ey
  apply ht
  linear_combination -(y.pt.2-x.pt.2)*ex + (y.pt.1-x.pt.1)*ey

theorem avoid_new (x y : Plane) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Ico (0:ℝ) 1, line x (shift t x) s ≠ shift t y := by
  by_cases h : x = y
  · subst y
    filter_upwards [self_mem_nhdsWithin] with t ht s hs eq
    have ex := congrArg (fun p : Plane => p.pt.1) eq
    simp [line,shift] at ex
    have pos : 0 < t := ht
    nlinarith [mul_lt_mul_of_pos_right hs.2 pos]
  filter_upwards [shift_cost.eventually (gt_mem_nhds (dist_pos.mpr h))] with t ht s hs eq
  have d := line_dist x (shift t x) s 1
  rw [line_one,eq,dist_comm,shifted_dist,shift_move,abs_of_neg (sub_neg.mpr hs.2)] at d
  have b := mul_le_of_le_one_left (show 0 ≤ N (t,t^2) by rw [← shift_move t x]; exact dist_nonneg)
    (show -(s-1) ≤ 1 by linarith [hs.1])
  exact ht.not_ge (d.trans_le b)

end Oct.Motion.PlaneLift
