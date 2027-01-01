import OctGridBound

/-! A lower bound for every sufficiently large block budget. The two drawings
are an enlarged model and an assembly of unit translates. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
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


/-- Approximate a block at scale n by a tree of at most 288 (n+1)
unit blocks, with bounded Hausdorff error and a distant new terminal. -/
theorem examples (n : ℕ) (hn : 0<n) :
    ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block),
      Layout s A P ∧ Layout t B Q ∧ P.length = 1 ∧ Q.length ≤ 288*(n+1) ∧
      (∀ a ∈ P, a.scale = n) ∧ (∀ b ∈ Q, b.scale = 1) ∧
      Metric.hausdorffDist (ink P) (ink Q) ≤ 30 ∧
      (n:ℝ)/4-22 ≤ Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
  let a : Block := ⟨0,n,by exact_mod_cast hn,id,.base⟩
  have p := Layout.one a
  have h := (compact p).2.1
  rw [ink_one] at h
  obtain ⟨L,cap,cover⟩ := part_boxes a hn le_rfl
  obtain ⟨C,S,Q,net,limit,active,reach⟩ := select_area h cover
  obtain ⟨⟨B,q⟩,unit⟩ := net.plan.packet
  have eq := net.size
  refine ⟨_,_,_,_,_,_,p,q,rfl,by omega,?_,unit,network_gap net reach active,mark_gap net reach⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  rfl


/-- Linear growth is necessary at every block budget from 51840 on.
The denominator comes from 288 blocks per scale step, 30 units of
drawing error, and the quarter-scale separation of the first junction. -/
theorem witnesses {k : ℕ} (hk : 51840 ≤ k) :
    ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block),
      Layout s A P ∧ Layout t B Q ∧ P.length = 1 ∧ Q.length ≤ k ∧
      0 < Metric.hausdorffDist (ink P) (ink Q) ∧
      Metric.hausdorffDist (ink P) (ink Q) ≤ 30 ∧
      (k:ℝ)/1152-45/2 < Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ∧
      (k:ℝ)/69120 * Metric.hausdorffDist (ink P) (ink Q) <
        Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
  let n := k/288-1
  have hn : 0<n := by omega
  obtain ⟨s,t,A,B,P,Q,p,q,one,many,_,_,small,far⟩ := examples n hn
  have cap : (k:ℝ) < 288*((n:ℝ)+2) := by exact_mod_cast (show k < 288*(n+2) by omega)
  have lo : (51840:ℝ) ≤ k := by exact_mod_cast hk
  have gap : (k:ℝ)/1152-45/2 < Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
    linarith only [far,cap]
  refine ⟨_,_,_,_,_,_,p,q,one,by omega,?_,small,gap,?_⟩
  · have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (compact p).2.1.nonempty (compact q).2.1.nonempty
      (compact p).1.isBounded (compact q).1.isBounded
    refine lt_of_le_of_ne Metric.hausdorffDist_nonneg ?_
    intro zero
    have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp zero.symm
    rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero] at gap
    linarith only [lo,gap]
  linarith only [lo,gap,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) k)]

/-- Any all-scale Lipschitz constant grows at least linearly in the budget. -/
theorem lower {k : ℕ} (hk : 51840 ≤ k) {K : ℝ}
    (valid : ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
      Layout s A P → Layout t B Q → P.length ≤ k → Q.length ≤ k →
      Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
        K * Metric.hausdorffDist (ink P) (ink Q)) :
    (k:ℝ)/69120 < K := by
  obtain ⟨s,t,A,B,P,Q,p,q,one,many,pos,_,_,gap⟩ := witnesses hk
  exact lt_of_mul_lt_mul_right (gap.trans_le (valid p q (by omega) many)) pos.le

end Oct.GridProof
#print axioms Oct.GridProof.examples
#print axioms Oct.GridProof.witnesses
#print axioms Oct.GridProof.lower
