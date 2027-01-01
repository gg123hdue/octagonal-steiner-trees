import MotionObjective
import MotionArcs
import OctBottle
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.LinearPMap

/-! Active rows come from norming linear forms, so differentiability is
unnecessary here. Strict rounding is used only to rule out interlacing
active arcs. Bottlenecks are the actual minimax infima on *all* labels. -/

set_option autoImplicit false
noncomputable section
open Filter Oct.MST
open scoped Topology
namespace Oct.Motion

abbrev XY := ℝ × ℝ

structure Gauge (G : XY → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ G z
  hom : ∀ c : ℝ, 0 < c → ∀ z, G (c • z) = c * G z
  add : ∀ x y, G (x+y) ≤ G x + G y

set_option backward.isDefEq.respectTransparency false in
theorem Gauge.support {G : XY → ℝ} (g : Gauge G) (z : XY) :
    ∃ f : XY →ₗ[ℝ] ℝ, f z = G z ∧ ∀ x, f x ≤ G x := by
  by_cases h : z = 0
  · subst z
    have hz := g.hom 2 (by norm_num) 0
    rw [smul_zero] at hz
    exact ⟨0, by simp; linarith, g.nonneg⟩
  let f : XY →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton z (G z) h
  refine (exists_extension_of_le_sublinear f G g.hom g.add ?_).imp
    (fun φ hp => ⟨?_, hp.2⟩)
  · rintro ⟨x,hx⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [smul_eq_mul, RingHom.id_apply]
    rcases le_or_gt c 0 with k | k
    · exact (mul_nonpos_of_nonpos_of_nonneg k (g.nonneg z)).trans (g.nonneg _)
    · exact (g.hom c k z).ge
  · rw [← f.domain.coe_mk z (Submodule.mem_span_singleton_self _), hp.1,
        LinearPMap.mkSpanSingleton'_apply_self]

variable {V E W : Type} [Fintype V] [AddCommGroup W] [Module ℝ W]

theorem bottle_pos {D : V → V → ℝ} (hd : ∀ x y, x ≠ y → 0 < D x y)
    (x y : V) (hxy : x ≠ y) : 0 < bottle D x y := by
  by_contra! hn
  have path := reach_at D x y
  have short : ∀ i j, Reach D (bottle D x y) i j → i = j := by
    intro i j p
    unfold Reach at p
    induction p with
    | refl => rfl
    | @tail j k _ step ih =>
      have h : j = k := by
        by_contra h
        exact (hd j k h).not_ge (step.trans hn)
      exact ih.trans h
  exact hxy (short _ _ path)

/-- Boundary labels, developed coordinates, intrinsic comparison distances
and the enumeration of all old active unordered pairs. The time-dependent
distances need only be geometrically meaningful in a neighbourhood of zero. -/
structure Frame (V E W : Type) [AddCommGroup W] [Module ℝ W] where
  p : V → XY
  X : W →ₗ[ℝ] (V → XY)
  G : XY → ℝ
  D : V → V → ℝ
  d : W → ℝ → V → V → ℝ
  left : E → V
  right : E → V
  gauge : Gauge G
  injective : Function.Injective X
  symm : ∀ x y, D x y = D y x
  nonneg : ∀ x y, 0 ≤ D x y
  pos : ∀ x y, x ≠ y → 0 < D x y
  zero : ∀ v, d v 0 = D
  near : ∀ v x y, ContinuousAt (fun t => d v t x y) 0
  symmetric : ∀ v, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, d v t x y = d v t y x
  lower : ∀ v, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y,
    G ((p x - p y) + t • (X v x - X v y)) ≤ d v t x y
  sep : ∀ e, left e ≠ right e
  active : ∀ e, bottle D (left e) (right e) = D (left e) (right e)
  straight : ∀ e, G (p (left e) - p (right e)) = D (left e) (right e)
  covers : ∀ x y, x ≠ y → bottle D x y = D x y →
    ∃ e, Pair (left e) (right e) x y

namespace Frame

variable (f : Frame V E W)

abbrev B := bottle f.D
abbrev b (v : W) (t : ℝ) := bottle (f.d v t)

omit [Fintype V] in
theorem ultra : Ultra f.B := bottle_ultra f.symm

omit [Fintype V] in
theorem bound (x y : V) : f.B x y ≤ f.D x y := bottle_edge (f.nonneg _ _)

theorem positive (x y : V) (h : x ≠ y) : 0 < f.B x y := bottle_pos f.pos x y h

def index (e : E) : Level f.B :=
  ⟨_, mem_levels.mpr ⟨f.positive _ _ (f.sep e), _, _, rfl⟩⟩

theorem onto : Function.Surjective f.index := by
  rintro ⟨r, hr⟩
  obtain ⟨hp, x, y, he⟩ := mem_levels.mp hr
  obtain ⟨i,j,hij,ha,hb⟩ := level_step f.ultra f.bound (reach_at f.D) hp x y he
  obtain ⟨e, h⟩ := f.covers i j hij ha
  refine ⟨e, Subtype.ext ?_⟩
  change f.B (f.left e) (f.right e) = r
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hb
  · exact (f.ultra.symm _ _).trans hb

def norming (e : E) : XY →ₗ[ℝ] ℝ :=
  (f.gauge.support (f.p (f.left e) - f.p (f.right e))).choose

def A (e : E) : W →ₗ[ℝ] ℝ where
  toFun v := f.norming e (f.X v (f.left e) - f.X v (f.right e))
  map_add' x y := by simp; ring
  map_smul' c v := by simp only [map_smul, Pi.smul_apply, ← smul_sub, RingHom.id_apply]

omit [Fintype V] in
theorem support (e : E) (v : W) (t : ℝ) :
    f.B (f.left e) (f.right e) + t * f.A e v ≤
      f.G ((f.p (f.left e) - f.p (f.right e)) +
        t • (f.X v (f.left e) - f.X v (f.right e))) := by
  have h := (f.gauge.support (f.p (f.left e) - f.p (f.right e))).choose_spec
  change f.norming e _ = _ ∧ ∀ x, f.norming e x ≤ f.G x at h
  apply le_trans _ (h.2 _)
  rw [map_add, h.1, f.straight e, map_smul, smul_eq_mul, B, f.active e]
  exact le_rfl

theorem slack (η : Level f.B → ℝ) (v : W) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, f.B x y < f.D x y →
      shifted η t x y ≤ f.d v t x y := by
  refine eventually_all.mpr (fun x => eventually_all.mpr (fun y => ?_))
  by_cases h : f.B x y < f.D x y
  · have hlt := (shift_continuous η x y).eventually_lt (f.near v x y)
      (by simpa [f.zero] using h)
    filter_upwards [hlt] with t ht _
    exact ht.le
  · exact Eventually.of_forall (fun _ k => False.elim (h k))

/-- The predicate on pairs can be unrestricted, or exclude one unordered
pair. Each inactive constraint is handled by its original strict slack. -/
theorem perturbed (v : W) (η : Level f.B → ℝ) (P : V → V → Prop)
    (eqs : ∀ e, ∀ x y, P x y → Pair (f.left e) (f.right e) x y →
      f.A e v = η (f.index e)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, P x y → shifted η t x y ≤ f.d v t x y := by
  filter_upwards [f.lower v, f.symmetric v, f.slack η v] with t lo sy sl x y hp
  by_cases h : x = y
  · subst y
    rw [shift_self f.ultra]
    exact (f.gauge.nonneg _).trans (lo _ _)
  rcases (f.bound x y).lt_or_eq with hs | ha
  · exact sl _ _ hs
  obtain ⟨e,he⟩ := f.covers x y h ha
  have k := (f.support e v t).trans (lo _ _)
  rw [eqs e x y hp he] at k
  have k' : shifted η t (f.left e) (f.right e) ≤ f.d v t (f.left e) (f.right e) := by
    unfold shifted delta
    rw [dite_eq_left (show f.B (f.left e) (f.right e) ∈ positives f.B from (f.index e).property)]
    exact k
  rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact k'
  · rw [shift_symm f.ultra, sy]
    exact k'

theorem full_bound (v : W) (η : Level f.B → ℝ)
    (eqs : ∀ e, f.A e v = η (f.index e)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, shifted η t x y ≤ f.b v t x y := by
  have h := f.perturbed v η (fun _ _ => True) (fun e _ _ _ _ => eqs e)
  filter_upwards [h, shift_order η] with t k o
  exact bottle_greatest (shift_ultra f.ultra o) (fun i j => k i j trivial)

theorem deleted_bound (one : Fintype.card (Level f.B) = 1) (bad : E)
    (v : W) (η : Level f.B → ℝ) (eqs : ∀ e, e ≠ bad → f.A e v = η (f.index e)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, ¬Pair (f.left bad) (f.right bad) x y →
      shifted η t x y ≤ f.b v t x y := by
  have h := f.perturbed v η (fun x y => ¬Pair (f.left bad) (f.right bad) x y)
    (fun e _ _ hp he => eqs e (fun h => hp (h ▸ he)))
  filter_upwards [h, shift_order η] with t k o
  exact bottle_except (shift_ultra f.ultra o) (shift_single f.positive one η t) _ _
    k (bottle_nonneg _) (reach_at _)

end Frame

end Oct.Motion
