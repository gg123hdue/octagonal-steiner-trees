import OctFillOrder

/-! The residual comparisons can be restricted to drawings admitting
a terminal obstruction with nonzero pressure at the terminal itself. -/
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

def ActiveTrap (s : Finset Plane) (P : List Block) :=
  Difficult s P ∧ ∃ a∈P, (∀ b∈P, a.place p₅∈b.sites → b=a) ∧
    Nonempty (Charges s P) ∧ (∃ family, BasisRates P family) ∧
    ∀ (c : Charges s P) family, BasisRates P family → Pinned c a family ∧ ¬OrderedTest c a family

theorem active_trap {m : ℕ} (p : Layout s A P) (slots : P.length≤m)
    (jam : ¬Approx s P m) :
    ∃ Q B, Layout s B Q ∧ Q.length=P.length ∧ ink Q=ink P ∧ ActiveTrap s Q := by
  obtain ⟨Q,B,a,j,size,art,bad,mark,alone⟩ := witness_frame p slots jam
  refine ⟨_,_,j,size,art,structural j (size.trans_le slots) bad,
    a,mark,alone,charges_exist j,axes_exist j,?_⟩
  intro c family base
  have pressure : Pinned c a family := by
    by_contra none
    exact bad (pinned_open j base c mark alone (size.trans_le slots) none)
  exact ⟨pressure,fun order => no_pins c order pressure⟩

def hard_pairs (m : ℕ) (K : ℝ) :=
  ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
      Layout s A P → Layout t B Q → P.length ≤ m → Q.length ≤ m →
      ((P.length<m ∧ ActiveTrap s P) ∨ (Q.length<m ∧ ActiveTrap t Q)) →
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q)

theorem matrix_reduction {m : ℕ} {K : ℝ} (nn : 0≤K) :
    Budget m K ↔ Fixed m K ∧ hard_pairs m K := by
  constructor
  · intro rule
    constructor
    · intro _ _ _ _ _ _ p q sl tl;exact rule p q sl.le tl.le
    intro _ _ _ _ _ _ p q sl tl _;exact rule p q sl tl
  rintro ⟨test,stop⟩ s t C H P Q p q lp lq
  by_contra! bad
  apply bad.not_ge
  rcases budget_reduction nn test p q lp lq bad with ⟨lo,stale⟩|⟨lo,stale⟩
  · obtain ⟨R,B,h,size,art,tight⟩ := active_trap p lp stale
    rw [← art]
    exact stop h q (size.trans_le lp) lq (.inl ⟨size.trans_lt lo,tight⟩)
  obtain ⟨R,B,h,size,art,tight⟩ := active_trap q lq stale
  rw [← art]
  exact stop p h lp (size.trans_le lq) (.inr ⟨size.trans_lt lo,tight⟩)

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.matrix_reduction
#print axioms Oct.Fill.Motion.active_trap
