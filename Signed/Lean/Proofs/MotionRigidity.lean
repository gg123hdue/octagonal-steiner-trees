import MotionGeometry
import MotionSpace

/-! The main theorem combines a concrete tree layout, a local optimum
and the geometric hypotheses on the developed comparison metric. -/

set_option autoImplicit false
noncomputable section
open Filter Module Oct.MST
open scoped Topology
namespace Oct.Motion

def radii {V : Type} [Fintype V] (a : V → XY) : ℝ :=
  ∑ i, (flatten a i)^2

theorem radii_line {V : Type} [Fintype V] (p v : V → XY) (t : ℝ) :
    radii (p + t • v) = radius (flatten p) (flatten v) t := by
  simp only [radii, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, radius]

namespace Layout

variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
  [DecidableEq M] [DecidableEq K] (z : Layout M J K)
  (g : Survey (Labels M K) z.p) (U : Set (Tree.Parameters M J))
  (α ε : ℝ) (D : (Labels M K → XY) → ℝ) (S : Finset (Labels M K × Labels M K))

def objective (a : Labels M K → XY) :=
  α * mass (bottle (g.d a)) (marked M K) + ε * D a

/-- Only a local maximum against same-cost movements inside U is required. -/
def LocalMax : Prop :=
  ∀ᶠ a in 𝓝 z.p, z.Feasible U a →
    z.objective g α ε D a ≤ z.objective g α ε D z.p ∧
    (z.objective g α ε D a = z.objective g α ε D z.p → radii a ≤ radii z.p)

/-- The first option admits local affine lower supports on admissible lines.
The second takes a minimum over a fixed nonempty list of pairs. -/
def Extra : Prop :=
  (∀ v : Labels M K → XY, (∀ᶠ t in 𝓝 (0 : ℝ), z.Feasible U (z.p + t • v)) →
    ∃ c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), D z.p + t * c ≤ D (z.p + t • v)) ∨
  ∃ h : S.Nonempty, ∀ a, D a = least (bottle (g.d a)) S h

def AvoidsCut : Prop :=
  ∀ i, i+1 < Fintype.card (Labels M K) →
    g.order i ∈ marked M K → g.order (i+1) ∉ marked M K →
    (g.order i, g.order (i+1)) ∉ S ∧ (g.order (i+1), g.order i) ∉ S

structure Rigid : Prop where
  pure : z.s = 0 ∨ z.s = 1
  allMarked : marked M K = Finset.univ
  noFree : IsEmpty K
  count : Fintype.card (Labels M K) = Fintype.card M + 1
  levels : Fintype.card (Level (bottle (g.d z.p))) = 1
  saturated : g.arcs.card + 3 = 2 * Fintype.card (Labels M K)
  triangulation : Fills g.arcs 0 (Fintype.card (Labels M K) - 1)
  common : ∃ c : ℝ, 0 < c ∧ (∀ x y, x ≠ y → bottle (g.d z.p) x y = c) ∧
    (∀ e : ↥g.arcs, g.d z.p (g.order e.val.1) (g.order e.val.2) = c ∧
      g.G (z.p (g.order e.val.1) - z.p (g.order e.val.2)) = c)

section Line

variable {W : Type} [AddCommGroup W] [Module ℝ W]
  (X : W →ₗ[ℝ] (Labels M K → XY)) (hi : Function.Injective X)
  (hr : z.Realizable X) (hu : U ∈ 𝓝 (z.l,z.s))

def along (v : W) (t : ℝ) := D (z.p + t • X v)

include hr hu in
omit [DecidableEq M] [DecidableEq K] in
theorem bonus_line (hd : z.Extra g U D S) :
    Bonus (g.frame X hi).b (z.along D X) S := by
  rcases hd with h | ⟨ht,h⟩
  · left
    intro v
    obtain ⟨c,hc⟩ := h (X v) (hr v U hu)
    exact ⟨c,by simpa only [along, zero_smul, add_zero] using hc⟩
  · exact Or.inr ⟨ht,fun v t => h _⟩

include hr hu in
theorem max_line (hm : z.LocalMax g U α ε D) :
    LexMax (flatten z.p) (flatten.comp X)
      (score α ε (marked M K) (g.frame X hi).b (z.along D X)) := by
  intro v
  filter_upwards [(linear_path z.p (X v)).eventually hm, hr v U hu] with t h k
  change z.objective g α ε D (z.p + t • X v) ≤ z.objective g α ε D (z.p + (0:ℝ) • X v) ∧
    (z.objective g α ε D (z.p + t • X v) = z.objective g α ε D (z.p + (0:ℝ) • X v) →
      radius (flatten z.p) (flatten (X v)) t ≤ radius (flatten z.p) (flatten (X v)) 0)
  rw [← radii_line, ← radii_line, zero_smul, add_zero]
  exact h k


variable [FiniteDimensional ℝ W]

include hr hu hi in
theorem rigidity_of_space
    (ha : 0 ≤ α) (he : 0 ≤ ε) (hd : z.Extra g U D S) (ht : z.AvoidsCut g S)
    (hm : z.LocalMax g U α ε D) (hmk : 2 ≤ Fintype.card M)
    (start : g.order 0 ∈ marked M K)
    (hfix : 2 * Fintype.card (Labels M K) ≤ finrank ℝ W + 4)
    (hmix : z.mixed → 2 * Fintype.card (Labels M K) ≤ finrank ℝ W + 3) :
    z.Rigid g := by
  have b := z.bonus_line g U D S X hi hr hu hd
  have k := z.max_line g U α ε D X hi hr hu hm
  have n : 3 ≤ Fintype.card (Labels M K) := by rw [label_count]; omega
  obtain ⟨pure, marked_all, one, sat, _, tri, hcom⟩ :=
    varying_levels (g.boundary X hi) ha he b start ht k z.mixed n hfix hmix
  have hempty : IsEmpty K := by
    refine ⟨fun i => ?_⟩
    have h : (Sum.inr i : Labels M K) ∈ marked M K := by rw [marked_all]; simp
    simp [marked] at h
  refine ⟨?_, marked_all, hempty, ?_, one, sat, tri, hcom⟩
  · unfold mixed at pure
    rcases z.lo.eq_or_lt with e | e
    · exact Or.inl e.symm
    · exact Or.inr (le_antisymm z.hi (le_of_not_gt (fun h => pure ⟨e,h⟩)))
  · rw [label_count, Fintype.card_eq_zero_iff.mpr hempty, add_zero]

end Line

/-- Main result. The dimension and realizability of the two spaces,
the active row system, its rank and the chord bound are all conclusions
of prior lemmas, not hypotheses on the input. -/
theorem rigidity (hu : U ∈ 𝓝 (z.l,z.s)) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (hd : z.Extra g U D S) (ht : z.AvoidsCut g S) (hm : z.LocalMax g U α ε D)
    (hmk : 2 ≤ Fintype.card M) (start : g.order 0 ∈ marked M K) : z.Rigid g := by
  by_cases mix : z.mixed
  · have : Nonempty J := z.junction hmk
    have h := z.dim_mixed
    exact z.rigidity_of_space g U α ε D S z.Xmix z.mixed_inj (z.mixed_real mix)
      hu ha he hd ht hm hmk start (by omega) (fun _ => h)
  · exact z.rigidity_of_space g U α ε D S z.Xfix z.fixed_inj z.fixed_real
      hu ha he hd ht hm hmk start z.dim_fixed (fun h => False.elim (mix h))

end Layout
end Oct.Motion
