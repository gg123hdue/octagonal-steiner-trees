import OctStrictSync
import OctDirectPlane

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Finset
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {M J : Type} (t : Skeleton M J) [Fintype M] [Fintype J]
variable {H : V → ℝ}
def Secondary (H : V → ℝ) (z : M ⊕ J → V) :=
  ∀ m, mass (z+t.motions m) = mass z →
    spend H z ≤ spend H (z+t.motions m)

theorem strict_pair (cost : StrictCost H) {j k : J} {b : Bool} (e : t.child j b = Sum.inr k)
    {z : M ⊕ J → V} (secondary : t.Secondary H z) (a : V) :
    Delta N (-z (.inr j)) (z (t.child j (!b)))
      (z (t.child k false)) (z (t.child k true)) a = 0 →
    0 ≤ Delta H (-z (.inr j)) (z (t.child j (!b)))
      (z (t.child k false)) (z (t.child k true)) a := by
  intro dz
  have evenN (v : V) : N (-v) = N v := by simp
  have evenE := cost.sym
  have eq := t.spend_pair e z a N evenN
  rw [dz,add_zero] at eq
  have v := (LinearMap.range t.motions).add_mem (t.nudge_in j a) (t.nudge_in k a)
  obtain ⟨m,hm⟩ := v
  have low := secondary m (by rw [hm]; exact eq)
  rw [hm,t.spend_pair e z a H evenE] at low
  linarith only [low]

def LocalTie (H : V → ℝ) (z : M ⊕ J → V) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ m : J → V, (∀ j, N (m j) < ε) →
    mass (z+t.motions m) = mass z →
    spend H z ≤ spend H (z+t.motions m)

theorem extend_tie (cost : StrictCost H) {z : M ⊕ J → V}
    (minim : ∀ m, mass z ≤ mass (z + t.motions m))
    (minor : t.LocalTie H z) : t.Secondary H z := by
  obtain ⟨ε,ep,h⟩ := minor
  intro m tie
  let c := ε / (ε + mass m)
  have d := add_pos_of_pos_of_nonneg ep (mass_nonneg m)
  have cp : 0 < c := div_pos ep d
  have cq : c ≤ 1 := (div_le_one d).mpr (le_add_of_nonneg_right (mass_nonneg m))
  have small (j) : N ((c • m) j) < ε := by
    have hk : N (m j) ≤ mass m :=
      Finset.single_le_sum (f:=fun j => N (m j))
        (fun i _ => (Eucl_nonneg _).trans (Eucl_le_N _)) (mem_univ _)
    rw [Pi.smul_apply,N_smul,abs_of_pos cp]
    refine (mul_le_mul_of_nonneg_left hk cp.le).trans_lt ?_
    have hh : c * (ε + mass m) = ε := div_mul_cancel₀ _ d.ne'
    nlinarith only [hh,mul_pos cp ep]
  have equal : mass (z+t.motions (c • m)) = mass z := by
    refine le_antisymm ?_ (minim _)
    rw [map_smul]
    have low := spend_convex N_add_le N_smul z (t.motions m) cp.le cq
    change mass _ ≤ (1-c) * mass z + c * mass (z+t.motions m) at low
    rw [tie] at low
    linarith only [low]
  have low := spend_convex cost.triangle cost.hom z (t.motions m) cp.le cq
  have hi := h _ small equal
  rw [map_smul] at hi
  apply le_of_mul_le_mul_left _ cp
  linarith only [low,hi]

variable {z D : M ⊕ J → V} {l : M ⊕ J → ℝ} {a : J}

theorem linked_strict (cost : StrictCost H) {f : M ⊕ J → V}
    (force : ∀ j, Tri (-D (.inr j)) (D (t.child j false)) (D (t.child j true))
        (-f (.inr j)) (f (t.child j false)) (f (t.child j true)))
    (ray : ∀ e, z e = l e • D e) (positive : ∀ e, 0 < l e)
    (secondary : t.Secondary H z) : t.Linked D := by
  intro j k b e
  have L : Tri (D (t.child j b)) (-D (.inr j)) (D (t.child j (!b)))
      (f (t.child j b)) (-f (.inr j)) (f (t.child j (!b))) := by
    cases b
    · exact (force j).rotate.flip
    · exact (force j).rotate.rotate
  rw [e] at L
  have alt := Tie.sync cost L (force k) (positive (.inr j)) (positive (t.child j (!b)))
    (positive (t.child k false)) (positive (t.child k true)) (fun w => by
      have hm := t.strict_pair cost e secondary w
      simp only [ray,smul_neg] at hm ⊢
      exact hm)
  rw [Select.range_eq,Select.range_eq]
  ext x
  cases b <;> rcases alt with ⟨i,r⟩|⟨i,r⟩ <;>
    simp [fan,Bool.not_true,Bool.not_false] at i r ⊢ <;>
    simp only [i,r,e] <;> tauto

/-- A secondary minimum on a positive trivalent topology in the plane
admits one signed octagonal frame and a proper colouring. -/
theorem strict_uniform (cost : StrictCost H) (root : t.out none=.inr a)
    (minim : ∀ m, mass z ≤ mass (z + t.motions m))
    (secondary : t.Secondary H z)
    (ray : ∀ e, z e = l e • D e) (positive : ∀ e, 0 < l e)
    (unit : ∀ e, N (D e) = 1) :
    InFrame (t.fan D a 0) (t.fan D a 1) (t.fan D a 2) ∧
    ∃ c, t.proper c ∧ ∀ i, D i = signed (t.inks i) (t.fan D a (c i)) := by
  obtain ⟨f,_,H⟩ := t.tree_forces minim ray positive unit
  have d := t.linked_strict cost H ray positive secondary
  have inj : ∀ j, Function.Injective (t.fan D j) := fun j => tri_injective (H j)
  exact ⟨(H a).frame,direct_paint d inj root⟩

end Oct.Arbor.Skeleton

#print axioms Oct.Arbor.Skeleton.extend_tie
#print axioms Oct.Arbor.Skeleton.strict_uniform
