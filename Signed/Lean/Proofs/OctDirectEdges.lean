import OctDirectForce

/-! Finite edge calibration without any smoothness or general position. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.Direct
open Oct.Lattice
open scoped Classical
local notation "V" => (ℝ × ℝ)

variable {ι : Type*} [Fintype ι]

def atEdge (i : ι) : V →ₗ[ℝ] (ι → V) where
  toFun x j := if j = i then x else 0
  map_add' := by intro x y; ext j <;> by_cases e : j = i <;> simp [e]
  map_smul' := by intro c x; ext j <;> by_cases e : j = i <;> simp [e]

theorem isolated (i : ι) (x : V) : mass (atEdge i x) = N x := by
  have val (j : ι) : N (atEdge i x j) = if j = i then N x else 0 := by
    change N (if j = i then x else 0) = _
    split <;> simp
  simp only [mass,val,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem reconstruct (z : ι → V) : (∑ i, atEdge i (z i)) = z := by
  funext j
  rw [Finset.sum_apply]
  change (∑ i, if j = i then z i else (0:V)) = _
  simp

theorem pair (L : V →ₗ[ℝ] ℝ) :
    ∃ f : V, ∀ x, L x = dot f x := by
  refine ⟨(L (1,0),L (0,1)),fun x => ?_⟩
  have e : x = x.1 • ((1,0):V) + x.2 • ((0,1):V) := by ext <;>simp
  calc
    L x = L (x.1 • ((1,0):V) + x.2 • ((0,1):V)) := congrArg L e
    _ = _ := by rw [map_add,map_smul,map_smul]; simp [dot]; ring

/-- Each edge has an octagonal support. All supports taken together
annihilate the allowed edge variations, including any internal zeroes. -/
theorem equilibrium (z : ι → V) (W : Submodule ℝ (ι → V))
    (low : ∀ y ∈ W, mass z ≤ mass (z+y)) :
    ∃ f : ι → V, (∀ i, Polar (f i) ∧ dot (f i) (z i) = N (z i)) ∧
      ∀ y ∈ W, ∑ i, dot (f i) (y i) = 0 := by
  obtain ⟨L,val,zero,dom⟩ := norming mass mass_nonneg mass_smul mass_add W z low
  choose f hf using (fun i : ι => pair (L.comp (atEdge i)))
  have eq (i : ι) (v : V) : L (atEdge i v) = dot (f i) v := hf i v
  have total (x : ι → V) : ∑ i, dot (f i) (x i) = L x := by
    simp_rw [← eq]
    rw [← map_sum, reconstruct]
  have pol (i : ι) : Polar (f i) := fun x => by
    rw [← eq]
    exact (dom _).trans_eq (isolated i x)
  have gap : (∑ i, (N (z i) - dot (f i) (z i))) = 0 := by
    rw [Finset.sum_sub_distrib, total, val, mass, sub_self]
  have sat := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ Finset.univ) => sub_nonneg.mpr (pol i (z i)))).mp gap
  exact ⟨f,fun i => ⟨pol i, (sub_eq_zero.mp (sat i (Finset.mem_univ i))).symm⟩,
    fun y hy => (total y).trans (zero _ hy)⟩

end Oct.Direct

#print axioms Oct.Direct.norming
#print axioms Oct.Direct.equilibrium
