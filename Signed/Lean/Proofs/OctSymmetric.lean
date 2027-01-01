import OctStress

/-! Pass from oriented attachment rates to symmetric pressures.
The factor two in the forest estimate accounts for both orders. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Pressure
open Finset

variable {I X H : Type*} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq X]
def sym (z : I × I → ℝ) (i j : I) := z (i,j) + z (j,i)

structure Forest (D : I → I → ℝ) (b : ℝ) (y : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ y i j
  comm : ∀ i j, y i j = y j i
  support : ∀ i j, y i j ≠ 0 → i ≠ j ∧ D i j = 1
  cap : ∀ U : Finset I, (∑ i ∈ U, ∑ j ∈ U, y i j) ≤ 2 * (b * ((U.card - 1 : ℕ) : ℝ))

omit [Fintype I] [DecidableEq I] in
theorem sym_forest {D : I → I → ℝ} {b : ℝ} (hs : ∀ i j, D i j = D j i)
    {z : I × I → ℝ} (hp : ∀ e, 0 ≤ z e)
    (ha : ∀ e : I × I, z e ≠ 0 → e.1 ≠ e.2 ∧ D e.1 e.2 = 1)
    (hc : ∀ U : Finset I, (∑ e ∈ U ×ˢ U, z e) ≤ b * ((U.card - 1 : ℕ) : ℝ)) :
    Forest D b (sym z) := by
  refine ⟨fun i j => add_nonneg (hp _) (hp _),fun i j => add_comm _ _,?_,?_⟩
  · intro i j h
    by_cases h' : z (i,j) = 0
    · have hz : z (j,i) ≠ 0 := by simpa [sym,h'] using h
      exact ⟨(ha _ hz).1.symm,(hs i j).trans (ha _ hz).2⟩
    · exact ha _ h'
  · intro U
    have hu := hc U
    rw [sum_product] at hu
    simp only [sym,sum_add_distrib]
    rw [sum_comm (f:=fun i j => z (j,i)),two_mul]
    exact add_le_add hu hu

variable {A : Arms X H} {m : I → X} {p : X → Vec} {D : I → I → ℝ}
  {g : I × I → Vec} {b : ℝ}

omit [DecidableEq I] in
theorem free_scatter {x : X} (hx : ∀ i, m i ≠ x) (z : I × I → ℝ) :
    (∑ e, z e • scatter m g e) x = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, scatter, flow_at]
  exact sum_eq_zero fun e _ => by simp [(hx _).symm]

theorem leaf_scatter (hm : Function.Injective m)
    (hg : ∀ i j, g (j,i) = -g (i,j)) (z : I × I → ℝ) (i : I) :
    (∑ e, z e • scatter m g e) (m i) = -∑ j, (sym z i j) • g (i,j) := by
  simp only [Finset.sum_apply,Fintype.sum_prod_type,Pi.smul_apply,scatter,flow_at,
    hm.eq_iff,smul_sub,smul_ite,smul_zero,sum_sub_distrib]
  have h₁ : ∑ j, ∑ k, (if i=k then z (j,k) • g (j,k) else 0)
      = ∑ j, z (j,i) • g (j,i) := by simp
  have h₂ : ∑ j, ∑ k, (if i=j then z (j,k) • g (j,k) else 0)
      = ∑ k, z (i,k) • g (i,k) := by rw [sum_comm];simp
  rw [h₁,h₂,←sum_sub_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [sym,add_smul,hg i j,smul_neg]
  abel

theorem Local.stresses [Fintype X] (local_min : Local A m p D b) (c : Contact m p D g)
    (hm : Function.Injective m) (hg : ∀ i j, g (j,i) = -g (i,j))
    (hs : ∀ i j, D i j = D j i) (hb : 0 < b) (hcost : A.cost p = aim I b) :
    ∃ (f : H → Vec) (y : I → I → ℝ),
      (∀ i, Supports (A.diff p i) (f i)) ∧ Forest D b y ∧
      (∀ x, (∀ i, m i ≠ x) → A.loads f x = 0) ∧
      (∀ i, A.loads f (m i) = -∑ j, y i j • g (i,j)) := by
  obtain ⟨f,z,hf,hz,ha,hc,hload,_⟩ := local_min.balance c hb hcost
  refine ⟨f,sym z,hf,sym_forest hs hz ha hc,?_,?_⟩
  · intro x hx
    rw [hload,free_scatter hx]
  · intro i
    rw [hload,leaf_scatter hm hg]

end Oct.Pressure
