import OctFillSeal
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
open Metric

/-- An exceptional drawing has a leaf end carrying a forced tight row
and a normalized balanced pressure, for every support and route choice. -/
def Frozen (s : Finset Plane) (P : List Block) :=
  Difficult s P ∧ ∃ a, a∈P ∧ (∀ b∈P, a.place p₅∈b.sites → b=a) ∧
    Nonempty (Charges s P) ∧ ∀ c : Charges s P, Pressure c ∧
      ∃ i : ↥(tickets c), external a i.val.1.1 i.val.1.2 ∧ stuckAt c i

def Reduced (m : ℕ) (K : ℝ) :=
  ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
      Layout s A P → Layout t B Q → P.length≤m → Q.length≤m →
      ((P.length<m ∧ Frozen s P) ∨ (Q.length<m ∧ Frozen t Q)) →
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q)

theorem final_test {m : ℕ} {K : ℝ} (nn : 0≤K) : Budget m K ↔ Fixed m K ∧ Reduced m K := by
  constructor
  · intro use
    constructor
    · intro _ _ _ _ _ _ p q lp lq;exact use p q lp.le lq.le
    intro _ _ _ _ _ _ p q lp lq _;exact use p q lp lq
  rintro ⟨test,obstructions⟩ s t C J L R p q lp lq
  by_contra! broken
  apply broken.not_ge
  rcases budget_reduction nn test p q lp lq broken with ⟨less,jam⟩|⟨less,jam⟩
  · obtain ⟨Q,B,a,q',sz,art,frozen,pick,live,set',fixed⟩ := needed_rows p lp jam
    rw [← art]
    apply obstructions q' q (sz.trans_le lp) lq
    exact .inl ⟨sz.trans_lt less,frozen,_,pick,live,set',fixed⟩
  obtain ⟨Q,B,a,q',sz,art,frozen,pick,live,set',fixed⟩ := needed_rows q lq jam
  rw [← art]
  apply obstructions p q' lp (sz.trans_le lq)
  exact .inr ⟨sz.trans_lt less,frozen,_,pick,live,set',fixed⟩

theorem freeze_gap {m : ℕ} (regular : ∀ {s A P}, Layout s A P → P.length<m → ¬Frozen s P)
    {K : ℝ} (nn : 0≤K) : Fixed m K ↔ Budget m K := by
  rw [final_test nn]
  refine ⟨fun test => ⟨test,?_⟩,And.left⟩
  rintro s t A B P Q p q _ _ (⟨l,a⟩|⟨lo,b⟩)
  · exact (regular p l a).elim
  exact (regular q lo b).elim

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.final_test
#print axioms Oct.Fill.Motion.freeze_gap
