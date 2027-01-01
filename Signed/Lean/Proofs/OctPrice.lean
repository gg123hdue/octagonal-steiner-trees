import OctPrim
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Weight on an arbitrary marked set. Retractions, perturbations and limits. -/
set_option autoImplicit false
noncomputable section
namespace Oct.MST
open Finset Filter Topology

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {B d : α → α → ℝ} {e : β → β → ℝ} {s : Finset α}

theorem ultra_attain (h : Ultra B) (s : Finset α) : TreeCost B s (mass B s) := by
  induction s using Finset.induction_on with
  | empty => rw [mass_empty]; exact .nil
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using (TreeCost.point (d:=B) x)
    obtain ⟨a,ha,fe⟩ := fee_eq B hs x
    rw [mass_insert h,fe]
    exact ih.edge hx ha

theorem ultra_minimum (h : Ultra B) (s : Finset α) :
    IsLeast {w | TreeCost B s w} (mass B s) := by
  refine ⟨ultra_attain h s,?_⟩
  intro w hw
  have e : bottle B = B := by
    funext x y
    exact le_antisymm (bottle_edge (h.nonneg x y))
      (bottle_greatest h (fun _ _ => le_rfl) x y)
  simpa only [e] using (TreeCost.lower h.nonneg h.symm hw)

def price (d : α → α → ℝ) (s : Finset α) : ℝ := mass (bottle d) s

theorem price_minimum (symm : ∀ x y, d x y = d y x) (s : Finset α) :
    IsLeast {w | TreeCost (bottle d) s w} (price d s) :=
  ultra_minimum (bottle_ultra symm) s

theorem price_map (hs : ∀ x y, d x y = d y x) (ht : ∀ x y, e x y = e y x)
    (f : α → β) (h : ∀ x y, e (f x) (f y) ≤ d x y) (s : Finset α) :
    price e (s.image f) ≤ price d s :=
  mass_map (bottle_ultra hs) (bottle_ultra ht) f s (fun x _ y _ => bott_map f h x y)

theorem price_retract (hs : ∀ x y, d x y = d y x) (ht : ∀ x y, e x y = e y x)
    (f : α → β) (g : β → α) (h : ∀ x y, e (f x) (f y) ≤ d x y)
    (l : ∀ x y, d (g x) (g y) ≤ e x y) (i : ∀ x ∈ s, g (f x) = x) :
    price e (s.image f) = price d s := by
  apply le_antisymm (price_map hs ht f h s)
  have q := price_map ht hs g l (s.image f)
  rw [image_image, image_congr (show Set.EqOn (g ∘ f) id (↑s) from i), image_id] at q
  exact q

theorem price_map_bound [Finite α] (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y, e x y = e y x) (f : α → β)
    {k ε : ℝ} (hk : 0 ≤ k) (he : 0 ≤ ε)
    (h : ∀ x y, e (f x) (f y) ≤ k * d x y + ε) (s : Finset α) :
    price e (s.image f) ≤ k * price d s + s.card * ε :=
  mass_image_le (bottle_ultra hs) (bottle_ultra ht) f he s
    (fun x _ y _ => bottle_map_bound f hk he h x y)

variable {g : α → α → ℝ}
theorem price_stable [Finite α] (hs : ∀ x y, d x y = d y x) (ht : ∀ x y, g x y = g y x)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ x y, |g x y - d x y| ≤ ε) (s : Finset α) :
    |price g s - price d s| ≤ s.card * ε := by
  have gp : ∀ i j, g (id i) (id j) ≤ 1 * d i j + ε := by
    intro i j; simp only [id_eq]; linarith only [(abs_le.mp (h i j)).2]
  have dp : ∀ i j, d (id i) (id j) ≤ 1 * g i j + ε := by
    intro i j; simp only [id_eq]; linarith only [(abs_le.mp (h i j)).1]
  have l := price_map_bound hs ht id zero_le_one he gp s
  have r := price_map_bound ht hs id zero_le_one he dp s
  rw [image_id] at l r
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩

theorem price_limit [Finite α] {ι : Type*} {l : Filter ι} {D : ι → α → α → ℝ}
    (hs : ∀ x y, d x y = d y x) (ht : ∀ n x y, D n x y = D n y x)
    (h : ∀ x y, Tendsto (fun n => D n x y) l (𝓝 (d x y))) (s : Finset α) :
    Tendsto (fun n => price (D n) s) l (𝓝 (price d s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let v : ℝ := ε / (s.card + 1 : ℝ)
  have hv : 0 < v := by unfold v; positivity
  have small : (s.card : ℝ) * v < ε := by
    have hmul : (s.card + 1 : ℝ) * v = ε := by
      unfold v; field_simp
    linarith
  have h' : ∀ᶠ n in l, ∀ x y, |D n x y - d x y| ≤ v := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    filter_upwards [Metric.tendsto_nhds.mp (h x y) v hv] with n hn using
      le_of_lt (by simpa [Real.dist_eq] using hn)
  filter_upwards [h'] with n hn
  rw [Real.dist_eq]
  exact (price_stable hs (ht n) hv.le hn s).trans_lt small

end Oct.MST
