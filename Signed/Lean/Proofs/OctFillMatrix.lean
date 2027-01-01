import OctFillJacobian

/-! The support rows can be recorded in one real coordinate for each
block, with no translation variables, and homotheties give a null vector. -/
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

variable {family : Block→Velocity} {c : Charges s P}

def BasisRates (P : List Block) (family : Block → Velocity) :=
  ∀ b, Anchored (family b) P ∧ ∀ d, (family b).rate d = if b=d then 1 else 0

theorem work_expansion (p : Layout s A P) (base : BasisRates P family)
    {h : Velocity} (lock : Anchored h P) (i : ↥(tickets c)) :
    work c h i = ∑ b∈P.toFinset, h.rate b * work c (family b) i := by
  obtain ⟨m,_⟩ := mem_filter.mp i.property
  obtain ⟨edge,active⟩ := mem_product.mp m
  have x := (remote_pair.mp edge).1
  have y := (remote_pair.mp edge).2.1
  have rate : ∑ b∈P.toFinset, h.rate b * (family b).rate i.val.2=h.rate i.val.2 := by
    rw [sum_eq_single i.val.2]
    · rw [(base _).2,ite_eq_left rfl,mul_one]
    · intro b _ ne;rw [(base _).2,ite_eq_right ne,mul_zero]
    exact fun old => (old active).elim
  unfold work
  simp_rw [mul_sub]
  rw [sum_sub_distrib,rate,expand_delta p base lock _ x _ y,map_sum]
  simp only [map_smul,smul_eq_mul]

/-- A uniform dilation leaves each tight comparison unchanged. -/
theorem row_zero (p : Layout s A P) (base : BasisRates P family) (i : ↥(tickets c)) :
    ∑ b∈P.toFinset, b.scale * work c (family b) i=0 := by
  let pure : Velocity := ⟨fun x => x.pt,Block.scale⟩
  have rigid : Anchored pure P := by
    intro b _ v _
    change (b.place v).pt=(b.place p₀).pt + b.scale • b.orient v.pt
    rw [show (b.place p₀).pt=b.base from by simp [Block.place,p₀,b.symmetry.zero_eq]]
    rfl
  have data := mem_filter.mp i.property
  have edge := remote_pair.mp (mem_product.mp data.1).1
  have one := c.touches _ _ edge
  have two := data.2.2
  change i.val.2.scale=dist i.val.1.1 i.val.1.2 at two
  change c.face i.val.1 (i.val.1.1.pt-i.val.1.2.pt)=dist i.val.1.1 i.val.1.2 at one
  change ∑ b∈P.toFinset, pure.rate b * work c (family b) i = _
  rw [← work_expansion p base rigid]
  exact sub_eq_zero.mpr (one.trans two.symm)

def MatrixPressure (c : Charges s P) (family : Block→Velocity) :=
  ∃ w : ↥(tickets c)→ℝ, Mixture w ∧ ∀ b∈P, ∑ i, w i*work c (family b) i=0

theorem pressure_iff (p : Layout s A P) (base : BasisRates P family) :
    Pressure c ↔ MatrixPressure c family := by
  constructor
  · rintro ⟨w,t,lim⟩
    exact ⟨_,t,fun b _ => lim _ (base b).1⟩
  rintro ⟨w,mix,steady⟩
  refine ⟨w,mix,?_⟩
  intro h lock
  simp_rw [work_expansion p base lock,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro b mb
  have term := steady _ (List.mem_toFinset.mp mb)
  simp_rw [mul_left_comm (w _) (h.rate b)]
  rw [← mul_sum,term,mul_zero]

theorem matrix_open {m : ℕ} (p : Layout s A P) (base : BasisRates P family) (c : Charges s P)
    (pick : a∈P) (live : ∀ b∈P, a.place p₅∈b.sites → b=a) (slots : P.length ≤ m)
    (σ : Block → ℝ)
    (sign : ∀ i : ↥(tickets c),
      0 ≤ ∑ b∈P.toFinset, σ b * work c (family b) i ∧
      (external a i.val.1.1 i.val.1.2 → 0 < ∑ b∈P.toFinset, σ b * work c (family b) i)) :
    Approx s P m := by
  obtain ⟨v,hv⟩ := arbitrary_rates p σ
  apply simultaneous p pick live hv _ slots
  apply weak_margin c
  intro i
  rw [work_expansion p base hv]
  exact sign i

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.matrix_open
#print axioms Oct.Fill.Motion.pressure_iff
#print axioms Oct.Fill.Motion.row_zero
