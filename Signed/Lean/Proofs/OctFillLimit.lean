import OctFillLone
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}

open Metric

/-- Releasing the active constraints may move old marks and rods.
Two-sided metric approximation alone suffices to pass a recovery bound. -/
theorem transfer_approx {m : ℕ} {K : ℝ} (nn : 0≤K) (valid : Fixed m K) (p : Layout s A P)
    (q : Layout t B Q) (hs : Approx s P m) (ht : Approx t Q m) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q) := by
  have step (D : ℝ) (hd : 0<D) : hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      K * (hausdorffDist (ink P) (ink Q)+2*D) + 2*D := by
    obtain ⟨s',A',P',p',sz,ds,dh⟩ := hs D hd
    obtain ⟨t',B',Q',q',tz,dt,dq⟩ := ht D hd
    rw [hausdorffDist_comm] at dh dq
    have via := error_sum (compact p').2.1.nonempty (compact q').2.1.nonempty
      (compact p').1.isBounded (compact q').1.isBounded (compact p).2.1.nonempty (compact q).2.1.nonempty
      (compact p).1.isBounded (compact q).1.isBounded dh dq
    have alive {s A P} (p : Layout s A P) : (↑s : Set Plane).Nonempty :=
      Finset.coe_nonempty.mpr (card_pos.mp (by obtain ⟨_,c⟩ := p.size;omega))
    have lower := error_sum (alive p) (alive q) s.finite_toSet.isBounded
      t.finite_toSet.isBounded (alive p') (alive q')
      s'.finite_toSet.isBounded t'.finite_toSet.isBounded ds dt
    exact lower.trans (add_le_add_left ((valid p' q' sz tz).trans (mul_le_mul_of_nonneg_left via nn)) _)
  by_contra! bad
  let d := hausdorffDist (↑s : Set Plane) (↑t : Set Plane)-K*hausdorffDist (ink P) (ink Q)
  have hz : 0 < d := sub_pos.mpr bad
  have cost : 0 < 4*(K+1) := by positivity
  let e := d/(4*(K+1))
  have h := step e (div_pos hz cost)
  have one : 4*(K+1)*e = d := mul_div_cancel₀ _ cost.ne'
  unfold d at one hz
  linarith only [one,h,hz]


theorem exact_vs_budget {m : ℕ} {K : ℝ} (nn : 0≤K)
    (all : ∀ {s A P}, Layout s A P → P.length ≤ m → Approx s P m) :
    Fixed m K ↔ Budget m K := by
  constructor
  · intro test _ _ _ _ _ _ p q sp sq
    exact transfer_approx nn test p q (all p sp) (all q sq)
  exact fun rule _ _ _ _ _ _ p q sp sq => rule p q sp.le sq.le

end Oct.Fill
#print axioms Oct.Fill.exact_vs_budget
#print axioms Oct.Fill.transfer_approx
