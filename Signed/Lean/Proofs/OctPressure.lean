import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Spanning-tree pressure. Finite convex mixtures from one-sided
variations on arbitrary finite families of planar positions. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Pressure
open Finset Filter Topology
abbrev Vec := ℝ × ℝ
def dot (x y : Vec) : ℝ := x.1 * y.1 + x.2 * y.2
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]
def pair (a b : V → Vec) : ℝ := ∑ i, dot (a i) (b i)

theorem realize (f : (V → Vec) →L[ℝ] ℝ) :
    ∃ v : V → Vec, ∀ a : V → Vec, f a = pair a v := by
  classical
  let u (i : V) : V → Vec := Pi.single i ((1,0) : Vec)
  let w (i : V) : V → Vec := Pi.single i ((0,1) : Vec)
  refine ⟨fun i => (f (u i), f (w i)), ?_⟩
  intro a
  have decomp : a = ∑ i, ((a i).1 • u i + (a i).2 • w i) := by
    funext i
    simp only [Finset.sum_apply]
    rw [sum_eq_single i]
    · simp [u,w]
    · intro j _ h
      simp [u,w,h.symm]
    · exact fun h => (h (mem_univ _)).elim
  calc f a
    _ = f (∑ i, ((a i).1 • u i + (a i).2 • w i)) := congrArg f decomp
    _ = _ := by simp [map_sum,pair,dot]

structure Mixture (w : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

omit [Fintype V] in
theorem mixture_of_mem (A : I → V → Vec) {x : V → Vec}
    (hx : x ∈ convexHull ℝ (Set.range A)) :
    ∃ w : I → ℝ, Mixture w ∧ ∑ i, w i • A i = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s,w,h₀,h₁,rfl⟩ := hx
  refine ⟨fun i => if i ∈ s then w i else 0, ⟨?_, ?_⟩, ?_⟩
  · intro i
    split
    · exact h₀ _ ‹_›
    · exact le_rfl
  · rwa [sum_ite_mem,univ_inter]
  · rw [affineCombination_eq_linear_combination _ _ _ h₁]
    simp only [ite_smul,zero_smul,sum_ite_mem,univ_inter]

theorem common_pressure (A : I → V → Vec) (B : J → V → Vec)
    (h : ∀ v, ∃ i j, pair (B j) v ≤ pair (A i) v) :
    ∃ (w : I → ℝ) (y : J → ℝ), Mixture w ∧ Mixture y ∧
      ∑ i, w i • A i = ∑ j, y j • B j := by
  have shared : ¬ Disjoint (convexHull ℝ (Set.range A)) (convexHull ℝ (Set.range B)) := by
    intro hd
    obtain ⟨f,u,t,hl,hm,hr⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull _ _) ((Set.finite_range A).isCompact_convexHull ℝ)
      (convex_convexHull _ _) ((Set.finite_range B).isClosed_convexHull ℝ) hd
    obtain ⟨v,hv⟩ := realize f
    obtain ⟨i,j,hij⟩ := h v
    rw [←hv, ←hv] at hij
    exact not_lt.mpr hij ((hl _ (subset_convexHull ℝ _ (Set.mem_range_self i))).trans
        (hm.trans (hr _ (subset_convexHull ℝ _ (Set.mem_range_self j)))))
  obtain ⟨x,ha,hb⟩ := Set.not_disjoint_iff.mp shared
  obtain ⟨w,hw,ew⟩ := mixture_of_mem A ha
  obtain ⟨y,hy,ey⟩ := mixture_of_mem B hb
  exact ⟨w,y,hw,hy,ew.trans ey.symm⟩


/-- A strict intercept gap persists for sufficiently small positive time.
This is used simultaneously for every inactive arm/tree pair. -/
theorem no_cross {a b r t : ℝ} (h : a < b) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), a + u*r < b + u*t := by
  have ha : Continuous (fun u : ℝ => a + u*r) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hb : Continuous (fun u : ℝ => b + u*t) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact (ha.continuousWithinAt.eventually_lt hb.continuousWithinAt (by simpa)).mono
    (fun _ e => e)

theorem variation (A : I → V → Vec) (B : J → V → Vec)
    (a : I → ℝ) (b : J → ℝ) (m : ℝ)
    (ha : ∀ i, a i ≤ m) (hb : ∀ j, m ≤ b j)
    (h : ∀ v, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ i j, b j + t * pair (B j) v ≤ a i + t * pair (A i) v) :
    ∀ v, ∃ (i : {i // a i = m}) (j : {j // b j = m}),
      pair (B j) v ≤ pair (A i) v := by
  intro v
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j,
      a i < b j → a i + t * pair (A i) v < b j + t * pair (B j) v := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : a i < b j
    · exact (no_cross he).mono (fun _ ht _ => ht)
    exact Eventually.of_forall (fun _ ht => (he ht).elim)
  obtain ⟨t,⟨i,j,hij⟩,ht,ht'⟩ := ((h v).and (hs.and self_mem_nhdsWithin)).exists
  have ep : b j ≤ a i := not_lt.mp (fun e => not_lt.mpr hij (ht i j e))
  have ei := le_antisymm (ha i) ((hb j).trans ep)
  have ej := le_antisymm (ep.trans (ha i)) (hb j)
  rw [ei,ej] at hij
  exact ⟨⟨i,ei⟩,⟨j,ej⟩,le_of_mul_le_mul_left (le_of_add_le_add_left hij) (show 0 < t from ht')⟩

end Oct.Pressure
