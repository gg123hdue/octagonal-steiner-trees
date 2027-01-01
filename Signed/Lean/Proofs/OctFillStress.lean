import OctFillMatrix
import Mathlib.Analysis.Convex.StdSimplex

/-! A normalized equilibrium using precisely the forced tight comparisons. -/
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
open scoped Filter

private theorem strong_balance {I : Type} [Fintype I] (S : Submodule ℝ (I → ℝ))
    (no : ∀ v∈S, (∀ i, 0≤v i) → ∀ i, v i=0) :
    ∃ w : I → ℝ, (∀ i, 0<w i) ∧ ∀ v∈S, ∑ i, w i * v i = 0 := by
  let basis (i : I) : I→ℝ := Pi.single i (1:ℝ)
  let O := convexHull ℝ (Set.range basis)
  have apart : Disjoint O (↑S:Set (I→ℝ)) := by
    apply Set.disjoint_left.mpr
    intro v hv low
    unfold O at hv
    rw [convexHull_range_eq_exists_affineCombination] at hv
    obtain ⟨H,w,h0,h1,rfl⟩ := hv
    rw [affineCombination_eq_linear_combination _ _ _ h1] at low
    have nn (j : I) : 0≤(∑ i∈H, w i • basis i) j := by
      rw [Finset.sum_apply]
      exact sum_nonneg (fun i mi => mul_nonneg (h0 i mi) (by by_cases same : i=j;subst j;simp [basis];simp [basis,Ne.symm same]))
    have gone := no _ low nn
    have zero : ∀ j∈H, w j=0 := by
      intro j mj
      have held := gone j
      rw [Finset.sum_apply,sum_eq_single j] at held
      · simpa [basis] using held
      · intro i _ ne;simp [basis,ne.symm]
      exact fun out => (out mj).elim
    rw [sum_eq_zero zero] at h1
    exact zero_ne_one h1
  obtain ⟨f,t,u,start,gap,bound⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull _ _) ((Set.finite_range basis).isCompact_convexHull ℝ) S.convex S.isClosed_of_finiteDimensional apart
  have lim : u<0 := by simpa using bound _ S.zero_mem
  have flat (v : I→ℝ) (hv : v∈S) : f v=0 := by
    by_contra ne
    have step := bound _ (S.smul_mem (u/f v) hv)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at step
    exact step.false
  refine ⟨fun i => -f (Pi.single i (1:ℝ)),fun i => neg_pos.mpr
    ((start _ (subset_convexHull ℝ _ (Set.mem_range_self i))).trans (gap.trans lim)),?_⟩
  intro v hv
  have pack : v=∑ i, v i • (Pi.single i (1:ℝ) : I→ℝ) := by
    funext i
    simp only [Finset.sum_apply]
    rw [sum_eq_single i]
    · simp
    · intro j _ ne;simp [ne.symm]
    · simp
  have c := congrArg f pack
  rw [flat _ hv,map_sum] at c
  simp only [map_smul,smul_eq_mul] at c
  simp_rw [neg_mul,mul_comm _ (v _)]
  rw [sum_neg_distrib,← c,neg_zero]

theorem full_pressure (c : Charges s P) (i : ↥(tickets c)) (stiff : stuckAt c i) :
    ∃ w : ↥(tickets c)→ℝ, Mixture w ∧
      (∀ j, 0<w j ↔ stuckAt c j) ∧ ∀ h, Anchored h P → ∑ j, w j*work c h j=0 := by
  let I := ↥(tickets c)
  let mask : (I→ℝ) →ₗ[ℝ] (I→ℝ) :=
    { toFun := fun v j => if stuckAt c j then v j else 0
      map_add' := by intro u v;ext j;simp only [Pi.add_apply];split <;> simp
      map_smul' := by intro r v;ext j;simp only [Pi.smul_apply];split <;> simp }
  have witness (j : I) : ∃ v∈ranges c, (∀ k, 0 ≤ v k) ∧ (¬stuckAt c j → 0<v j) := by
    by_cases locked : stuckAt c j
    · exact ⟨0,(ranges c).zero_mem,fun _ => le_rfl,fun no => (no locked).elim⟩
    unfold stuckAt at locked
    push Not at locked
    obtain ⟨h,⟨t,fe⟩,neq⟩ := locked
    exact ⟨_,⟨h,t,rfl⟩,fe,fun _ => lt_of_le_of_ne (fe _) neq.symm⟩
  choose seed inside nn free using witness
  let v := ∑ j, seed j
  have alive : v∈ranges c := (ranges c).sum_mem (fun j _ => inside j)
  let S := (ranges c).map mask
  have null (u : I→ℝ) (hu : u∈S) (nn' : ∀ j, 0≤u j) (j : I) : u j=0 := by
    obtain ⟨r,hr,rfl⟩ := hu
    change (if stuckAt c j then r j else 0) = 0
    by_cases weak : stuckAt c j
    · have add : Tiny (fun e => ∀ k : I, 0 ≤ v k+e*r k) := by
        refine (gather univ (fun k e => 0≤v k+e*r k) ?_).imp ?_
        swap
        · exact fun _ _ h k => h _ (mem_univ k)
        intro k _
        by_cases fixed : stuckAt c k
        · have a : 0≤r k := by simpa [mask,fixed] using nn' k
          have b : 0≤v k := by unfold v;rw [Finset.sum_apply];exact sum_nonneg fun t _ => nn t _
          exact always fun _ he => add_nonneg b (mul_nonneg he.le a)
        have pos : 0<v k := by
          unfold v;rw [Finset.sum_apply]
          exact sum_pos' (fun u _ => nn u _) ⟨_,mem_univ k,free _ fixed⟩
        exact (affine (c:=0) (d:=r k) pos).imp fun _ _ test => by linarith
      obtain ⟨ε,he,ok⟩ := add
      obtain ⟨h,shape,cash⟩ := (show ∃ h, Anchored h P ∧ work c h=v+(ε/2) • r from
        (ranges c).add_mem alive ((ranges c).smul_mem _ hr))
      have pe := half_pos he
      have good := ok _ pe (half_lt_self he)
      have cleared := weak h ⟨shape,by rw [cash];exact good⟩
      rw [cash,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at cleared
      rw [ite_eq_left weak]
      have b : 0≤v j := by unfold v;rw [Finset.sum_apply];exact sum_nonneg fun t _ => nn t _
      have a : 0≤r j := by simpa [mask,weak] using nn' j
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [b,cleared]) pe) a
    exact ite_eq_right weak
  obtain ⟨g,pos,stable⟩ := strong_balance S null
  let w (j : I) := if stuckAt c j then g j else 0
  have yes (j : I) : 0<w j ↔ stuckAt c j := by by_cases yes : stuckAt c j <;> simp [w,yes,pos j]
  have nonneg (j : I) : 0≤w j := by unfold w;split;exact (pos j).le;exact le_rfl
  have total : 0<∑ j,w j := sum_pos' (fun j _ => nonneg j) ⟨i,mem_univ _,(yes i).mpr stiff⟩
  refine ⟨fun j => w j/(∑ k,w k),⟨fun j => div_nonneg (nonneg _) total.le,by rw [← sum_div,div_self total.ne']⟩,?_,?_⟩
  · intro j;rw [div_pos_iff_of_pos_right total,yes]
  intro h shape
  have res := stable (mask (work c h)) ⟨_,⟨h,shape,rfl⟩,rfl⟩
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div]
  suffices (∑ j,w j*work c h j)=0 by rw [this,zero_div]
  convert res using 1
  apply sum_congr rfl
  intro j _
  simp [w,mask,ite_mul,mul_ite]

end Motion
end Oct.Fill
#print axioms Oct.Fill.Motion.full_pressure
