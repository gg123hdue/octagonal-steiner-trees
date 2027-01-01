import OctLocalStop
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

open Sector
variable {s t' : Finset Plane} {P Q : List Block}
  {a b c d a' b' : Block} {A B : Assembly.Matrix} {i j z : Plane}

open Oct.Proximity

variable {k : ℕ}

theorem degree_test (cage : Cage x y t D) (paid : Plane → Prop)
    (rate : ∀ j ∈ Model.six, paid j → Four (shift x y t j) D)
    (stops : ¬ paid p₂ → Stop x y t D)
    (hi : i=p₀ ∨ i=p₁ ∨ i=p₂) (over : cap k*D < N (shift x y t i)) :
    ∃ W : Finset Plane, W ⊆ Model.six ∧ i ∈ W ∧ k<W.card ∧ ∀ j ∈ W, ¬ paid j := by
  have siteI : i ∈ Model.six := by rcases hi with rfl|rfl|rfl <;> simp [Model.six]
  have debt : ¬ paid i := by
    intro h
    exact over.not_ge ((four.mpr (rate i siteI h)).trans (le_mul_of_one_le_left cage.hd (one_cap k)))
  by_cases zero : k=0
  · subst k
    exact ⟨{i},singleton_subset_iff.mpr siteI,mem_singleton_self _,by simp,
      fun j e => (mem_singleton.mp e).symm ▸ debt⟩
  have high (j : ℕ) (hj : j ≤ k) : ¬ N (shift x y t i) ≤ cap j*D :=
    fun e => over.not_ge (e.trans (mul_le_mul_of_nonneg_right (monotone_cap hj) cage.hd))
  have origin : i=p₀ := by
    rcases hi with h|rfl|rfl
    · exact h
    · exact (high 1 (by omega) (price_first cage)).elim
    exact (high 1 (by omega) (price_short cage)).elim
  subst i
  have pay2 : paid p₂ := by
    by_contra nd
    exact high 1 (by omega) (price_joint cage (stops nd))
  have pr := rate p₂ (by simp [Model.six]) pay2
  have n01 : p₀ ≠ p₁ := dist_pos.mp (by rw [d01];linarith only [rL,u_pos])
  have n04 : p₀ ≠ p₄ := dist_pos.mp (by rw [d04];linarith only [rL,u_pos])
  have n05 : p₀ ≠ p₅ := dist_pos.mp (by rw [d05];linarith only [rL,u_pos])
  have n14 : p₁ ≠ p₄ := dist_pos.mp (by rw [d14];linarith only [rL,u_pos])
  have n15 : p₁ ≠ p₅ := dist_pos.mp (by rw [d15];linarith only [rL,u_pos])
  have n45 : p₄ ≠ p₅ := dist_pos.mp (by rw [d45];linarith only [rL,u_pos])
  by_cases one : k=1
  · subst k
    by_cases p : paid p₁
    · have nd : ¬ paid p₅ := fun v => high 1 le_rfl (price_end15 cage pr
        (rate _ (by simp [Model.six]) p) (rate _ (by simp [Model.six]) v))
      exact ⟨{p₀,p₅},by simp [Model.six],by simp,by simp [n05],by simp [debt,nd]⟩
    exact ⟨{p₀,p₁},by simp [Model.six],by simp,by simp [n01],by simp [debt,p]⟩
  have nd4 : ¬ paid p₄ := fun v => high 2 (by omega) (price_end24 cage pr
    (rate _ (by simp [Model.six]) v))
  have nd5 : ¬ paid p₅ := fun v => high 2 (by omega) (price_end25 cage pr
    (rate _ (by simp [Model.six]) v))
  by_cases two : k=2
  · subst k
    exact ⟨{p₀,p₄,p₅},by intro j mj;simp only [mem_insert,mem_singleton] at mj;rcases mj with rfl|rfl|rfl <;> simp [Model.six],by simp,by simp [n04,n05,n45],by simp [debt,nd4,nd5]⟩
  have nd1 : ¬ paid p₁ := fun v => high 3 (by omega) (price_end21 cage pr
    (rate _ (by simp [Model.six]) v))
  have low : k<4 := lt_of_not_ge (fun h => high 4 h (price_free cage pr))
  exact ⟨{p₀,p₁,p₄,p₅},by intro j mj;simp only [mem_insert,mem_singleton] at mj;rcases mj with rfl|rfl|rfl|rfl <;> simp [Model.six],by simp,
    by simpa [n01,n04,n05,n14,n15,n45] using low,by simp [debt,nd1,nd4,nd5]⟩

theorem degree_on (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (side : a'=a ∨ a'=a.opposite) (hi : i=p₀ ∨ i=p₁ ∨ i=p₂)
    (over : ∀ v ∈ t', cap k * D < dist (a'.place i) v) :
    ∃ U : Finset Plane, U ⊆ a.sites ∧ a'.place i ∈ U ∧ k<U.card ∧ ∀ v ∈ U, ¬ Leaf P v := by
  have sa : a'.sites=a.sites := side.elim (fun e => e ▸ rfl) (fun e => e.symm ▸ a.opposite_sites)
  obtain ⟨b,mb,c,sc,n⟩ := get_match p q hd pq qp lp lq ma side
  obtain ⟨x,y,eq,axes⟩ := n.fit.local_data
  have cage : Cage x y (c.scale-a'.scale) D :=
    ⟨hd.le,three (axes J₀ (by simp)),three (axes J₃ (by simp))⟩
  have vi : i ∈ Model.six := by rcases hi with rfl|rfl|rfl <;> simp [Model.six]
  have far := over _ (q.tree.cover.member mb (mark_of_tip sc vi))
  rw [oriented_shift a' (eq i)] at far
  have rate (j : Plane) (mj : j ∈ Model.six) (l : Leaf P (a'.place j)) :
      Four (shift x y (c.scale-a'.scale) j) D := by
    apply four.mp
    rw [shift,← oriented_shift a' (eq j)]
    exact n.cost j mj l
  obtain ⟨W,subW,mW,high,allW⟩ := degree_test cage (fun j => Leaf P (a'.place j)) rate
    (at_shared p q hd pq qp lp lq ma sa mb sc n.fit (eq p₂)) hi far
  refine ⟨W.image a'.place,?_,mem_image_of_mem _ mW,?_,?_⟩
  · intro z h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact mark_of_tip sa (subW m)
  · rwa [card_image_of_injective _ a'.inj]
  intro z h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  exact allW j m

end Oct.LocalBound
