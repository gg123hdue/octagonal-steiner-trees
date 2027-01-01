import OctFillStress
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
open Oct.Pressure

/-- A finite matrix equilibrium, touching the specified attachment mark. -/
def Pinned (c : Charges s P) (a : Block) (family : Block → Velocity) :=
  ∃ w : ↥(tickets c) → ℝ, Mixture w ∧ (∀ b∈P,∑ i,w i*work c (family b) i=0) ∧
    ∃ i : ↥(tickets c), external a i.val.1.1 i.val.1.2 ∧ 0<w i

theorem pinned_open {m : ℕ} (p : Layout s A P) {family : Block→Velocity}
    (base : BasisRates P family) (c : Charges s P)
    (pick : a∈P) (live : ∀ b∈P, a.place p₅∈b.sites → b=a) (slots : P.length ≤ m)
    (free : ¬Pinned c a family) : Approx s P m := by
  by_contra no
  obtain ⟨i,key,lock⟩ := locked_or_open c p pick live slots no
  obtain ⟨w,fee,yes,pay⟩ := full_pressure c i lock
  exact free ⟨w,fee,fun b _ => pay _ (base b).1,_,key,(yes i).mpr lock⟩

theorem affine_theorem (p : Layout s A P) {family : Block→Velocity}
    (base : BasisRates P family) (c : Charges s P) (a : Block) :
    (¬Pinned c a family) ↔
      ∃ σ : Block→ℝ, ∀ i : ↥(tickets c), 0≤∑ b∈P.toFinset, σ b*work c (family b) i ∧
      (external a i.val.1.1 i.val.1.2 → 0<∑ b∈P.toFinset, σ b*work c (family b) i) := by
  constructor
  · intro no
    let I := ↥(tickets c)
    have give (i : I) : ∃ v∈ranges c, (∀ j, 0≤v j) ∧
        (external a i.val.1.1 i.val.1.2 → 0<v i) := by
      by_cases key : external a i.val.1.1 i.val.1.2
      · have turn : ¬stuckAt c i := by
          intro bad
          obtain ⟨w,fee,yes,pay⟩ := full_pressure c i bad
          exact no ⟨w,fee,fun b _ => pay _ (base b).1,_,key,(yes i).mpr bad⟩
        unfold stuckAt at turn
        push Not at turn
        obtain ⟨h,⟨lock,test⟩,gap⟩ := turn
        exact ⟨_,⟨h,lock,rfl⟩,test,fun _ => (test i).lt_of_ne gap.symm⟩
      exact ⟨0,(ranges c).zero_mem,fun _ => le_rfl,fun e => (key e).elim⟩
    choose test held weak open' using give
    obtain ⟨h,lock,sum⟩ := (show ∃ h, Anchored h P ∧ work c h=∑ i,test i from
       (ranges c).sum_mem fun i _ => held i)
    refine ⟨h.rate,?_⟩
    intro i
    rw [← work_expansion p base lock,sum,Finset.sum_apply]
    exact ⟨sum_nonneg (fun j _ => weak j _),fun edge =>
      sum_pos' (fun j _ => weak j _) ⟨i,mem_univ _,open' _ edge⟩⟩
  rintro ⟨σ,test⟩ ⟨w,mix,zero,i,edge,pos⟩
  obtain ⟨v,ready⟩ := arbitrary_rates p σ
  have cost : ∑ j, w j * work c ⟨v,σ⟩ j=0 := by
    simp_rw [work_expansion p base ready,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro b mb
    have term := zero _ (List.mem_toFinset.mp mb)
    simp_rw [mul_left_comm (w _) (σ b)]
    rw [← mul_sum,term,mul_zero]
  have step (j : ↥(tickets c)) : 0≤work c ⟨v,σ⟩ j := by
    rw [work_expansion p base ready];exact (test _).1
  apply cost.not_gt
  apply sum_pos' (fun j _ => mul_nonneg (mix.nonneg _) (step _))
  exact ⟨i,mem_univ _,mul_pos pos (by rw [work_expansion p base ready];exact (test _).2 edge)⟩

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.affine_theorem
