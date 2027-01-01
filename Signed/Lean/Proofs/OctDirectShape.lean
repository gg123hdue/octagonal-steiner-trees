import OctDirectUniform
import OctTint

/-! The actual coordinates of a secondary minimum on a trivalent topology. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Finset
open scoped Classical
variable {M J : Type} (t : Skeleton M J)
local notation "V" => (ℝ × ℝ)

open Oct.Motion
variable [Fintype M] [Fintype J] [Nonempty J]

theorem expose_frame {d : Fan} (f : InFrame (d 0) (d 1) (d 2)) :
    ∃ (F : V → V) (s : ℝ) (σ : Fin 3 → Fin 3),
      Move F ∧ 0 ≤ s ∧ s ≤ 1 ∧ Function.Injective σ ∧
      ∀ i, F (d i) = Motion.ray s (σ i) := by
  obtain ⟨T,t,hT,a,b,he⟩ := f
  have heq : Set.range (T ∘ d) = Set.range (Motion.ray t) := by
    rw [Select.range_eq]
    exact he
  have mem : ∀ i, ∃ j, Motion.ray t j = T (d i) := by
    intro i
    change T (d i) ∈ Set.range (Motion.ray t)
    rw [←heq]
    exact ⟨i,rfl⟩
  choose σ e using mem
  have sur : Function.Surjective σ := by
    intro j
    obtain ⟨i,hi⟩ := (heq.symm ▸ Set.mem_range_self (f:=Motion.ray t) j :
      Motion.ray t j ∈ Set.range (T ∘ d))
    exact ⟨i,ray_inj a b ((e i).trans hi)⟩
  exact ⟨T,t,σ,hT,a,b,Finite.injective_iff_surjective.mpr sur,fun i => (e i).symm⟩

theorem direct_orient {z : M ⊕ J → V}
    (positive : ∀ i, 0 < N (z i))
    (minim : ∀ m, mass z ≤ mass (z + t.motions m))
    (secondary : t.LeastChords z) :
    ∃ (R : Tree M J) (F : V → V) (s : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ e, F (z e) = R.diff s (N ∘ z) e := by
  let D i := (N (z i))⁻¹ • z i
  have unit (i) : N (D i) = 1 := by
    simp only [D,N_smul,abs_of_pos (inv_pos.mpr (positive i))]
    exact inv_mul_cancel₀ (positive i).ne'
  have dir (i) : z i = N (z i) • D i := (smul_inv_smul₀ (positive i).ne' _).symm
  obtain ⟨j,hj⟩ := t.junction
  obtain ⟨frame,c,hc,col⟩ := t.direct_uniform hj minim secondary dir positive unit
  obtain ⟨F,s,σ,hF,h0,h1,hσ,hd⟩ := expose_frame frame
  refine ⟨decorate hc hσ,F,s,rfl,hF,h0,h1,?_⟩
  intro e
  have hm := congrArg F (dir e)
  rw [hF.scalar,col,signed_move hF,hd,←mul_smul,mul_comm] at hm
  exact hm

def vec (p : Tree.Node M J → V) (e : M ⊕ J) := p (some e) - p (t.parent e)

/-- The directions give a single motion-tree formula for *all* vertices. -/
theorem direct_shape {p : Tree.Node M J → V}
    (positive : ∀ i, 0 < N (t.vec p i))
    (minim : ∀ m, mass (t.vec p) ≤ mass (t.vec p + t.motions m))
    (secondary : t.LeastChords (t.vec p)) :
    ∃ (R : Tree M J) (F : V → V) (s : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ i, F (p i - p none) = R.nodePoint s (N ∘ t.vec p) i := by
  obtain ⟨R,F,s,r,h,a,b,eq⟩ := t.direct_orient positive minim secondary
  refine ⟨R,F,s,r,h,a,b,?_⟩
  refine integrate (q:=fun i => F (p i - p none)) r (by rw [h.sub,sub_self]) ?_
  intro e
  change F (p (some e) - p none) - F (p (t.parent e) - p none) = _
  rw [← h.sub,sub_sub_sub_cancel_right]
  exact eq e

end Oct.Arbor.Skeleton

#print axioms Oct.Arbor.Skeleton.direct_shape
