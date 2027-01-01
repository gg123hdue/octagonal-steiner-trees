import MotionRegular
import MotionEquilateral

/-! Rank rigidity from the actual Steiner budget on the marked disk.
The perturbed trees and their lifts are constructed in MotionRegular. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth Oct.MST Filter
open scoped Topology
namespace Oct.Motion.Layout

variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
  [DecidableEq M] [DecidableEq K]
  (z : Layout M J K) (T : Mesh (Labels M K)) (n : ℕ)
  (α ε : ℝ) (D : (Labels M K → XY) → ℝ)

/-- The competitors are arbitrary positive placements with the first
mark fixed and with intrinsic Steiner infimum within the given budget. -/
def Within (a : Labels M K → XY) : Prop :=
  Positive T.faces (Mesh.placement a) ∧ a (.inl none) = 0 ∧ bill T a ≤ z.cost

def IntrinsicMaximum : Prop :=
  ∀ᶠ a in 𝓝 z.p, z.Within T a →
    value T n α ε D a ≤ value T n α ε D z.p ∧
    (value T n α ε D a = value T n α ε D z.p → radii a ≤ radii z.p)

def IntrinsicBonus : Prop :=
  (∀ v : Labels M K → XY,
    (∀ᶠ t in 𝓝 (0 : ℝ), z.Within T (z.p + t • v)) →
      ∃ c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), D z.p + t * c ≤ D (z.p + t • v)) ∨
  ∃ (S : Finset (Labels M K × Labels M K)) (h : S.Nonempty), Omits T S ∧
    ∀ a, D a = least (bottle (T.delta n a)) S h

theorem neighbourhood (h : z.Regular T) (hp : Positive T.faces (Mesh.placement z.p)) :
    ∃ U ∈ 𝓝 (z.l,z.s), ∀ᶠ a in 𝓝 z.p, z.Feasible U a → z.Within T a := by
  obtain ⟨V,hv,U,hu,w⟩ := mem_nhds_prod_iff.mp (h.bill_le hp)
  refine ⟨U,hu,?_⟩
  filter_upwards [T.positive_near z.p hp,eventually_mem_set.mpr hv] with a pos ha feasible
  obtain ⟨m,hm,_,_,_,_,base,leaves,cost⟩ := feasible
  have k := w (show (a,m) ∈ V ×ˢ U from ⟨ha,hm⟩)
  exact ⟨pos,base,(k ⟨base,leaves⟩).trans_eq cost⟩

theorem rank_steiner (h : z.Regular T) (hp : Positive T.faces (Mesh.placement z.p))
    (ha : 0 ≤ α) (he : 0 ≤ ε) (hd : z.IntrinsicBonus T n D)
    (hm : z.IntrinsicMaximum T n α ε D) (hmk : 2 ≤ Fintype.card M) :
    ∃ c : T.Cycle, c.r (.inl none) = 0 ∧ T.ExactSides c ∧
      z.Rigid (c.survey (.inl none) n z.p hp) := by
  obtain ⟨U,hu,near⟩ := z.neighbourhood T h hp
  apply z.rank_polygon T n U α ε D hp hu ha he _ _ hmk
  · rcases hd with line | tests
    · left
      intro v hv
      exact line v (hv.mp ((linear_path z.p v).eventually near))
    · exact Or.inr tests
  · filter_upwards [hm,near] with a best lift good
    exact best (lift good)

theorem extremal_disk (h : z.Regular T) (hp : Positive T.faces (Mesh.placement z.p))
    (ha : 0 ≤ α) (he : 0 ≤ ε) (hd : z.IntrinsicBonus T n D)
    (hm : z.IntrinsicMaximum T n α ε D) (hmk : 2 ≤ Fintype.card M) :
    (z.s = 0 ∨ z.s = 1) ∧ IsEmpty K ∧
      Fintype.card (Labels M K) = Fintype.card M + 1 ∧
      ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral n z.p l ∧
        (∀ i j, i ≠ j → bottle (T.delta n z.p) i j = l) ∧
        ∀ i j, i ≠ j → U.shares i j → T.delta n z.p i j = l := by
  obtain ⟨c,_,_,rigid⟩ := z.rank_steiner T n α ε D h hp ha he hd hm hmk
  exact ⟨rigid.pure,rigid.noFree,rigid.count,rigid.cells⟩

/-- The first extremum in the unit-disk reduction uses only a bound
on the Euclidean label radii and the unit budget. -/
theorem unit_disk (h : z.Regular T) (hp : Positive T.faces (Mesh.placement z.p))
    (ha : 0 ≤ α) (hmk : 2 ≤ Fintype.card M) (costOne : ∑ e, z.l e = 1)
    (slack : ∀ i, sqLen (z.p i) < 4)
    (maximal : ∀ a : Labels M K → XY, Positive T.faces (Mesh.placement a) →
      a (.inl none) = 0 → (∀ i, sqLen (a i) ≤ 4) → bill T a ≤ 1 →
      α * mass (bottle (T.delta n a)) (marked M K) ≤ α * mass (bottle (T.delta n z.p)) (marked M K) ∧
      (α * mass (bottle (T.delta n a)) (marked M K) = α * mass (bottle (T.delta n z.p)) (marked M K)
        → radii a ≤ radii z.p)) :
    (z.s = 0 ∨ z.s = 1) ∧ IsEmpty K ∧
      Fintype.card (Labels M K) = Fintype.card M + 1 ∧
      ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral n z.p l ∧
        (∀ i j, i ≠ j → bottle (T.delta n z.p) i j = l) ∧
        ∀ i j, i ≠ j → U.shares i j → T.delta n z.p i j = l := by
  refine z.extremal_disk T n α 0 (fun _ => 0) h hp ha le_rfl (Or.inl ?_) ?_ hmk
  · exact fun _ _ => ⟨0,Eventually.of_forall (fun _ => by simp)⟩
  have near : ∀ᶠ a in 𝓝 z.p, ∀ i, sqLen (a i) < 4 := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun a : Labels M K → XY => sqLen (a i)) := by
      unfold sqLen
      fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const (slack i)
  filter_upwards [near] with q small eligible
  have eq : z.cost = 1 := z.cost_eq.trans costOne
  simpa only [value,zero_mul,add_zero] using
    maximal q eligible.1 eligible.2.1 (fun i => (small i).le) (eligible.2.2.trans_eq eq)

end Oct.Motion.Layout
