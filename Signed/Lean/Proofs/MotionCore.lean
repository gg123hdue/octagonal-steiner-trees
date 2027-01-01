import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local two-sided optimization and rank of the active-row operator.
All motions are real.  Each comparison level gets its own independent scalar. -/

noncomputable section
open Filter Module
open scoped Topology
namespace Oct.Motion

variable {W ι E L : Type} [AddCommGroup W] [Module ℝ W] [Fintype ι]

/-- The translational gauge is already fixed in the coordinates. -/
def radius (p v : ι → ℝ) (t : ℝ) : ℝ := ∑ i, (p i + t * v i)^2

def LexMax (p : ι → ℝ) (X : W →ₗ[ℝ] (ι → ℝ)) (F : W → ℝ → ℝ) : Prop :=
  ∀ v, ∀ᶠ t in 𝓝 (0 : ℝ), F v t ≤ F v 0 ∧
    (F v t = F v 0 → radius p (X v) t ≤ radius p (X v) 0)

/-- A local affine minorant exact at the origin implies this weaker condition. -/
def Midpoint (F : W → ℝ → ℝ) (v : W) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), 2 * F v 0 ≤ F v t + F v (-t)

theorem both_signs {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), P t ∧ P (-t) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  exact hp.and (hn.eventually hp)

omit [AddCommGroup W] [Module ℝ W] in
theorem affine_midpoint {F : W → ℝ → ℝ} {v : W} {a : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), F v 0 + t * a ≤ F v t) : Midpoint F v := by
  filter_upwards [both_signs h] with t ht
  linarith [ht.1, ht.2]

theorem radius_identity (p v : ι → ℝ) (t : ℝ) :
    radius p v t + radius p v (-t) =
    2 * radius p v 0 + 2 * ∑ i, (t * v i)^2 := by
  unfold radius
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem kill_velocity {p : ι → ℝ} {X : W →ₗ[ℝ] (ι → ℝ)} {F : W → ℝ → ℝ}
    (hX : Function.Injective X) (hm : LexMax p X F) {v : W} (h : Midpoint F v) :
    v = 0 := by
  have hb := (both_signs (hm v)).and h
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ⟨⟨hp, tp⟩, ⟨hn, tn⟩⟩, mid⟩ :=
    (he.and (hb.filter_mono nhdsWithin_le_nhds)).exists
  have bp := tp (by linarith)
  have bn := tn (by linarith)
  have hs : ∑ i, (t * X v i)^2 ≤ 0 := by linarith [radius_identity p (X v) t]
  apply hX
  rw [map_zero]
  funext i
  have hi : (t * X v i)^2 ≤ ∑ j, (t * X v j)^2 :=
    Finset.single_le_sum (f := fun j => (t * X v j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hz : t * X v i = 0 := by nlinarith [hi.trans hs]
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt ht)

/-- One row per active edge, not per distinct edge length. -/
def rows (A : E → W →ₗ[ℝ] ℝ) (level : E → L) :
    (W × (L → ℝ)) →ₗ[ℝ] (E → ℝ) where
  toFun z e := A e z.1 - z.2 (level e)
  map_add' x y := by funext e; simp; ring
  map_smul' r x := by funext e; simp [mul_sub]

variable [FiniteDimensional ℝ W] [Fintype E] [Fintype L]

theorem rank_rows {p : ι → ℝ} {X : W →ₗ[ℝ] (ι → ℝ)} {F : W → ℝ → ℝ}
    (hX : Function.Injective X) (hm : LexMax p X F)
    (A : E → W →ₗ[ℝ] ℝ) (level : E → L) (occurs : Function.Surjective level)
    (mid : ∀ v (η : L → ℝ), (∀ e, A e v = η (level e)) → Midpoint F v) :
    finrank ℝ W + Fintype.card L ≤ Fintype.card E := by
  have inj : Function.Injective (rows A level) := by
    rintro ⟨v, η⟩ ⟨w, θ⟩ heq
    have hrow : ∀ e, A e (v - w) = (η - θ) (level e) := by
      intro e
      have hh : A e v - η (level e) = A e w - θ (level e) := congrFun heq e
      rw [map_sub, Pi.sub_apply]
      linarith
    have hzero := kill_velocity hX hm (mid _ _ hrow)
    have hvw := sub_eq_zero.mp hzero
    have het : η = θ := by
      funext l
      obtain ⟨e, rfl⟩ := occurs l
      have hh := hrow e
      rw [hzero, map_zero, Pi.sub_apply] at hh
      exact sub_eq_zero.mp hh.symm
    exact Prod.ext hvw het
  simpa only [Module.finrank_prod, Module.finrank_pi] using
    (LinearMap.finrank_le_finrank_of_injective inj)

/-- Rank with one deleted row. A remaining edge determines the single level. -/
theorem rank_delete {p : ι → ℝ} {X : W →ₗ[ℝ] (ι → ℝ)} {F : W → ℝ → ℝ}
    (hX : Function.Injective X) (hm : LexMax p X F)
    (A : E → W →ₗ[ℝ] ℝ) (level : E → L)
    (hone : Fintype.card L = 1) (hmany : 1 < Fintype.card E) (bad : E)
    (mid : ∀ v (η : L → ℝ), (∀ e, e ≠ bad → A e v = η (level e)) → Midpoint F v) :
    finrank ℝ W + 1 < Fintype.card E := by
  classical
  obtain ⟨l, hl⟩ := Fintype.card_eq_one_iff.mp hone
  have hgood : ∃ e : E, e ≠ bad := by
    by_contra! h
    have hcard := Fintype.card_eq_one_iff.mpr ⟨bad, h⟩
    omega
  obtain ⟨e, he⟩ := hgood
  let E' := {e : E // e ≠ bad}
  have hsurj : Function.Surjective (fun e : E' => level e.val) :=
    fun x => ⟨⟨e, he⟩, (hl (level e)).trans (hl x).symm⟩
  have hbound := rank_rows hX hm (fun j : E' => A j.val) _ hsurj
    (fun v η h => mid v η (fun j hj => h ⟨j, hj⟩))
  have hlt : Fintype.card E' < Fintype.card E := by
    apply Fintype.card_lt_of_injective_not_surjective
      (fun j : E' => j.val) Subtype.val_injective
    intro hs
    obtain ⟨j, hj⟩ := hs bad
    exact j.property hj
  omega

/-- Abstract rank conclusion. The local lower supports for the full and
deleted row systems are proved separately from the metric hypotheses. -/
theorem rank_rigidity {p : ι → ℝ} {X : W →ₗ[ℝ] (ι → ℝ)} {F : W → ℝ → ℝ}
    (hX : Function.Injective X) (hm : LexMax p X F)
    (A : E → W →ₗ[ℝ] ℝ) (level : E → L) (occurs : Function.Surjective level)
    (mid : ∀ v (η : L → ℝ), (∀ e, A e v = η (level e)) → Midpoint F v)
    (n : ℕ) (mixed free : Prop) (hn : 3 ≤ n) (hpos : 0 < Fintype.card L)
    (hdim : 2*n ≤ finrank ℝ W + 4) (hextra : mixed → 2*n ≤ finrank ℝ W + 3)
    (hcap : Fintype.card E + 3 ≤ 2*n)
    (hdel : Fintype.card L = 1 → Fintype.card E + 3 = 2*n → free →
      ∃ bad : E, ∀ v (η : L → ℝ), (∀ e, e ≠ bad → A e v = η (level e)) → Midpoint F v) :
    ¬mixed ∧ ¬free ∧ Fintype.card L = 1 ∧ Fintype.card E + 3 = 2*n ∧
      finrank ℝ W + 4 = 2*n := by
  have h := rank_rows hX hm A level occurs mid
  have hone : Fintype.card L = 1 := by omega
  have hsat : Fintype.card E + 3 = 2*n := by omega
  refine ⟨fun hx => ?_, fun hf => ?_, hone, hsat, by omega⟩
  · have := hextra hx
    omega
  · obtain ⟨bad, hb⟩ := hdel hone hsat hf
    have := rank_delete hX hm A level hone (by omega) bad hb
    omega

end Oct.Motion
