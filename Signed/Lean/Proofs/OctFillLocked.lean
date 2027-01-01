import OctFillPressure

/-! A locked contact at the chosen attachment mark. It is enough to
open each required row separately while maintaining every other row. -/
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


namespace Motion

def feasible (c : Charges s P) (h : Velocity) :=
  Anchored h P ∧ ∀ i : ↥(tickets c), 0 ≤ work c h i

def stuckAt (c : Charges s P) (i : ↥(tickets c)) :=
  ∀ h, feasible c h → work c h i = 0

theorem locked_or_open {m : ℕ} (c : Charges s P) (p : Layout s A P) (pick : a∈P)
    (live : ∀ b∈P, a.place p₅∈b.sites → b=a) (slots : P.length≤m)
    (jammed : ¬Approx s P m) :
    ∃ i : ↥(tickets c), external a i.val.1.1 i.val.1.2 ∧ stuckAt c i := by
  by_contra! free
  let I := ↥(tickets c)
  let U := Finset.univ.filter (fun i : I => external a i.val.1.1 i.val.1.2)
  have generate (i : I) : ∃ v∈ranges c, (∀ j, 0≤v j) ∧
      (i∈U → 0<v i) := by
    by_cases blocked : i∈U
    · have no := free i (mem_filter.mp blocked).2
      unfold stuckAt at no
      push Not at no
      obtain ⟨h,⟨lock,weak⟩,neq⟩ := no
      exact ⟨_,⟨h,lock,rfl⟩,weak,fun _ => lt_of_le_of_ne (weak i) neq.symm⟩
    exact ⟨0,(ranges c).zero_mem,fun _ => le_rfl,fun ok => (blocked ok).elim⟩
  choose jv hj ne open' using generate
  obtain ⟨h,yes,summed⟩ := (show ∃ h, Anchored h P ∧ work c h=∑ i, jv i from
    (ranges c).sum_mem fun i _ => hj i)
  apply jammed
  apply simultaneous p pick live yes _ slots
  apply weak_margin c
  intro i
  rw [summed,Finset.sum_apply]
  refine ⟨sum_nonneg (fun k _ => ne k _),?_⟩
  intro req
  exact sum_pos' (fun k _ => ne k _) ⟨i,mem_univ i,open' i (mem_filter.mpr ⟨mem_univ _,req⟩)⟩

/-- The velocities for different tight contacts need not be the same. -/
theorem separate_tests {m : ℕ} (c : Charges s P) (p : Layout s A P) (pick : a∈P)
    (live : ∀ b∈P, a.place p₅∈b.sites → b=a) (slots : P.length≤m)
    (each : ∀ i : ↥(tickets c), external a i.val.1.1 i.val.1.2 →
      ∃ h, feasible c h ∧ 0 < work c h i) : Approx s P m := by
  by_contra failure
  obtain ⟨i,ext,zero⟩ := locked_or_open c p pick live slots failure
  obtain ⟨h,old,up⟩ := each _ ext
  exact up.ne' (zero h old)

theorem budget_reduction {m : ℕ} {K : ℝ} (nn : 0≤K) (valid : Fixed m K)
    (p : Layout s A P) (q : Layout t B Q) (slots : P.length ≤ m) (slots' : Q.length ≤ m)
    (bad : K*Metric.hausdorffDist (ink P) (ink Q)< Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane)) :
    (P.length < m ∧ ¬Approx s P m) ∨ (Q.length < m ∧ ¬Approx t Q m) := by
  by_contra! no
  have both {s A P} (p : Layout s A P) (sl : P.length ≤m) (test : P.length < m → Approx s P m) :
      Approx s P m := by
    rcases sl.eq_or_lt with eq|lt
    · exact approx_of_fill (fillable p sl (.inr eq))
    exact test lt
  exact bad.not_ge (transfer_approx nn valid p q (both p slots no.1) (both q slots' no.2))

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.locked_or_open
#print axioms Oct.Fill.Motion.separate_tests
