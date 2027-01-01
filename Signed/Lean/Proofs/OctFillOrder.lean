import OctFillMixed

/-! Sparse release certificates by single columns. A move for the row now
being processed may harm unprocessed comparisons. -/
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

variable {family : Block→Velocity} (c : Charges s P)

/-- Rows at level 0 include the chosen acute tip. A positive signed
column at any row may lose only at a strictly higher level. -/
def OrderedTest (a : Block) (family : Block→Velocity) :=
  ∃ level : ↥(tickets c)→ℕ, ∀ i, external a i.val.1.1 i.val.1.2 ∨ level i≠0 →
    ∃ b∈P, ∃ sign : ℝ, 0<sign*work c (family b) i ∧
      ∀ j, sign*work c (family b) j < 0 → level i<level j

theorem no_pins (order : OrderedTest c a family) : ¬Pinned c a family := by
  rintro ⟨w,mix,ok,i,ext,old⟩
  obtain ⟨grade,test⟩ := order
  let support := univ.filter (fun j => 0<w j ∧ (external a j.val.1.1 j.val.1.2 ∨ grade j≠0))
  have one : i∈support := mem_filter.mpr ⟨mem_univ _,old,.inl ext⟩
  obtain ⟨j,mj,top⟩ := support.exists_max_image grade ⟨_,one⟩
  have eligible := (mem_filter.mp mj).2
  obtain ⟨b,hb,u,charge,further⟩ := test _ eligible.2
  have no (k : ↥(tickets c)) (_ : k∈univ) :
      0≤ w k*(u*work c (family b) k) := by
    rcases (mix.nonneg k).eq_or_lt with z|pos
    · rw [← z,zero_mul]
    apply mul_nonneg pos.le
    by_contra! drop
    have big := further k drop
    have mem : k∈support := mem_filter.mpr
      ⟨mem_univ _,pos,.inr (ne_of_gt ((Nat.zero_le _).trans_lt big))⟩
    exact big.not_ge (top _ mem)
  have release := sum_pos' no ⟨j,mem_univ _,mul_pos eligible.1 charge⟩
  simp_rw [mul_left_comm (w _) u] at release
  rw [← mul_sum,ok _ hb,mul_zero] at release
  exact release.false

theorem staged {m : ℕ} (p : Layout s A P) (base : BasisRates P family)
    (pick : a∈P) (live : ∀ b∈P, a.place p₅∈b.sites → b=a) (slots : P.length ≤ m)
    (order : OrderedTest c a family) : Approx s P m :=
  pinned_open p base c pick live slots (no_pins c order)

/-- The alternative applies in either order of a contact and with all ties. -/
theorem jam_set {m : ℕ} (p : Layout s A P) (base : BasisRates P family)
    (pick : a∈P) (live : ∀ b∈P, a.place p₅∈b.sites → b=a) (slots : P.length ≤ m)
    (no : ¬ Approx s P m) :
    ∃ S : Finset ↥(tickets c), (∃ i∈S, external a i.val.1.1 i.val.1.2) ∧
      ∀ i∈S, ∀ b∈P, ∀ d : ℝ, 0 < d * work c (family b) i →
        ∃ j∈S, d * work c (family b) j < 0 := by
  obtain ⟨i,external',lock⟩ := locked_or_open c p pick live slots no
  obtain ⟨w,mix,full,balance⟩ := full_pressure c i lock
  let S := univ.filter (fun j => 0<w j)
  refine ⟨S,⟨i,mem_filter.mpr ⟨mem_univ _,(full _).mpr lock⟩,external'⟩,?_⟩
  intro j hj b mb d sharp
  by_contra! dead
  have low (i : ↥(tickets c)) (_ : i∈univ) : 0≤w i*(d*work c (family b) i) := by
    rcases (mix.nonneg i).eq_or_lt with z|pos
    · rw [← z,zero_mul]
    exact mul_nonneg pos.le (dead i (mem_filter.mpr ⟨mem_univ _,pos⟩))
  have best := sum_pos' low ⟨j,mem_univ _,mul_pos (mem_filter.mp hj).2 sharp⟩
  simp_rw [mul_left_comm (w _) d] at best
  rw [← mul_sum,balance _ (base _).1,mul_zero] at best
  exact best.false

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.staged
#print axioms Oct.Fill.Motion.jam_set
