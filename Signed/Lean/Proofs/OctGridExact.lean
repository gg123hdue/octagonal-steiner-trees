import OctGridEqual

/-! A necessary linear factor even on pairs with identical block count. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric

/-- Strict separation for each exact count. Each terminal set has 5k+1
elements, and each drawing has exactly k six-terminal blocks. -/
theorem exact_witnesses {k : ℕ} (hk : 25920 ≤ k) :
    ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block),
      Layout s A P ∧ Layout t B Q ∧ P.length = k ∧ Q.length = k ∧
      s.card = 5*k+1 ∧ t.card = 5*k+1 ∧
      0 < hausdorffDist (ink P) (ink Q) ∧
      ((k:ℝ)/34560-3/4) * hausdorffDist (ink P) (ink Q) <
        hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
  let n := k/288-1
  let R := (k:ℝ)/34560-3/4
  have hn : 0<n := by omega
  have cap : (k:ℝ) < 288*((n:ℝ)+2) := by exact_mod_cast (show k < 288*(n+2) by omega)
  have lo : (25920:ℝ) ≤ k := by exact_mod_cast hk
  have nn : 0 ≤ R := by unfold R;linarith only [lo]
  have surplus : 0 < (n:ℝ)/4-22-30*R := by unfold R;linarith only [cap]
  let δ := ((n:ℝ)/4-22-30*R)/(4*(1+R))
  have pos : 0 < δ := div_pos surplus (by linarith only [nn])
  have pay : 4*(1+R)*δ=(n:ℝ)/4-22-30*R := mul_div_cancel₀ _ (by linarith only [nn])
  obtain ⟨s,t,A,B,P,Q,p,q,one,many,small,far⟩ := exact_area n k hn (by omega) pos
  have gap : R * hausdorffDist (ink P) (ink Q) < hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
    linarith only [far,pay,surplus,mul_le_mul_of_nonneg_left small nn]
  refine ⟨_,_,_,_,_,_,p,q,one,many,by rw [p.size.2,one],by rw [q.size.2,many],?_,gap⟩
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  refine lt_of_le_of_ne Metric.hausdorffDist_nonneg ?_
  intro zero
  have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp zero.symm
  rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero,← zero,mul_zero] at gap
  exact lt_irrefl _ gap

/-- The lower bound holds even for a recovery theorem restricted to
pairs of assemblies with exactly the same number of blocks. -/
theorem exact_lower {k : ℕ} (hk : 25920 ≤ k) {K : ℝ}
    (valid : ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
      Layout s A P → Layout t B Q → P.length = k → Q.length = k →
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q)) :
    (k:ℝ)/34560-3/4 < K := by
  obtain ⟨s,t,A,B,P,Q,p,q,one,many,_,_,pos,gap⟩ := exact_witnesses hk
  exact lt_of_mul_lt_mul_right (gap.trans_le (valid p q one many)) pos.le

theorem exact_linear {k : ℕ} (hk : 51840 ≤ k) {K : ℝ}
    (valid : ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
      Layout s A P → Layout t B Q → P.length = k → Q.length = k →
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q)) :
    (k:ℝ)/69120 < K := by
  have lo : (51840:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [lo,exact_lower (k:=k) (by omega) valid]

end Oct.GridProof
#print axioms Oct.GridProof.exact_witnesses
#print axioms Oct.GridProof.exact_lower
#print axioms Oct.GridProof.exact_linear
