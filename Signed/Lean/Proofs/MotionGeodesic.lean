import MotionGeometry
import MarkedRealize
import OctComparison

/-! A compact developed metric with interpolation. No direction
assumption at a putative intersection is needed. -/

set_option autoImplicit false
noncomputable section
open Filter Oct.Smooth
open scoped Topology
namespace Oct.Motion

theorem G_cont (n : ℕ) : Continuous (G n) := by
  have h : Continuous (fun p : XY => Oct.Rounded.ofPlane n (Oct.Plane.mk p)) := by
    have h₁ : Continuous (Oct.Rounded.ofPlane n) := by
      apply LipschitzWith.continuous (K := ⟨kappa n,(kappa_pos n).le⟩)
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact G_le n (x.pt-y.pt)
    exact h₁.comp Oct.Marked.continuous_plane_mk
  have k := h.dist (continuous_const (y := Oct.Rounded.ofPlane n (Oct.Plane.mk 0)))
  simpa only [Oct.Rounded.dist_def, sub_zero] using k

theorem strict_equality (n : ℕ) {x y : XY} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : G n x = a) (hy : G n y = b) (he : G n (x+y) = a+b) :
    a⁻¹ • x = b⁻¹ • y := by
  by_contra hn
  have hu : G n (a⁻¹ • x) = 1 := by
    rw [G_smul, abs_of_pos (inv_pos.mpr ha), hx, inv_mul_cancel₀ ha.ne']
  have hv : G n (b⁻¹ • y) = 1 := by
    rw [G_smul, abs_of_pos (inv_pos.mpr hb), hy, inv_mul_cancel₀ hb.ne']
  have hz := add_pos ha hb
  have h := unit_strict n hu hv hn (div_pos ha hz) (div_pos hb hz)
    (by rw [← add_div,div_self hz.ne'])
  rw [smul_smul, smul_smul,
    show a / (a+b) * a⁻¹ = (a+b)⁻¹ by field_simp,
    show b / (a+b) * b⁻¹ = (a+b)⁻¹ by field_simp,
    ← smul_add, G_smul, abs_of_pos (inv_pos.mpr hz), he, inv_mul_cancel₀ hz.ne'] at h
  exact (lt_irrefl _) h

theorem equality_part (n : ℕ) {x y : XY} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : t < 1)
    (hx : G n x = t*r) (hy : G n y = (1-t)*r) (he : G n (x+y) = r) :
    x = t • (x+y) := by
  have ha := mul_pos ht hr
  have hb := mul_pos (sub_pos.mpr hu) hr
  have e := strict_equality n ha hb hx hy (by rw [he]; ring)
  let d := (t*r)⁻¹ • x
  have e₁ : x = (t*r) • d := (smul_inv_smul₀ ha.ne' _).symm
  have e₂ : y = ((1-t)*r) • d := by unfold d; rw [e, smul_inv_smul₀ hb.ne']
  rw [e₁, e₂, ← add_smul, show t*r + (1-t)*r = r by ring, smul_smul t r d]

/-- Exact proportional points between two points and a positive initial
straight step are supplied by the face metric. -/
structure Surface (X V : Type) [TopologicalSpace X] (n : ℕ) where
  d : X → X → ℝ
  p : X → XY
  label : V → X
  inj : Function.Injective label
  nonneg : ∀ x y, 0 ≤ d x y
  sym : ∀ x y, d x y = d y x
  zero : ∀ x y, d x y = 0 ↔ x = y
  tri : ∀ x y z, d x z ≤ d x y + d y z
  lower : ∀ x y, G n (p x - p y) ≤ d x y
  continuous : ∀ x, Continuous (d x)
  develops : Continuous p
  split : ∀ x y (t : ℝ), 0 < t → t < 1 →
    ∃ z, d x z = t * d x y ∧ d z y = (1-t) * d x y
  seed : ∀ x y, x ≠ y → ∃ z, 0 < d x z ∧ d x z + d z y = d x y ∧
    G n (p x - p z) = d x z
  chart : ∀ m, (∀ i, m ≠ label i) → ∃ r : ℝ, 0 < r ∧
    ∀ x y, d m x < r → d m y < r → G n (p x - p y) = d x y

namespace Surface

variable {X V : Type} [TopologicalSpace X] {n : ℕ} (s : Surface X V n)

def On (x y z : X) := s.d x z + s.d z y = s.d x y
def Straight (x y : X) := G n (s.p x - s.p y) = s.d x y
def Interior (x : X) := ∀ i, x ≠ s.label i
def Clear (x y : X) := ∀ i, s.On x y (s.label i) → s.label i = x ∨ s.label i = y

theorem diag (x : X) : s.d x x = 0 := (s.zero _ _).mpr rfl

theorem pos {x y : X} (h : x ≠ y) : 0 < s.d x y :=
  lt_of_le_of_ne (s.nonneg _ _) (fun e => h ((s.zero x y).mp e.symm))

theorem rev {x y : X} (h : s.Straight x y) : s.Straight y x := by
  unfold Straight
  rw [Oct.Rounded.G_sub_comm, s.sym]
  exact h

theorem reverse_on {x y z : X} (h : s.On x y z) : s.On y x z := by
  unfold On
  rw [s.sym y z, s.sym z x, add_comm, s.sym y x]
  exact h

theorem substraight {x y z : X} (h : s.Straight x y) (k : s.On x y z) :
    s.Straight x z ∧ s.Straight z y := by
  have h₁ := s.lower x z
  have h₂ := s.lower z y
  have h₃ := G_add_le n (s.p x - s.p z) (s.p z - s.p y)
  rw [sub_add_sub_cancel] at h₃
  unfold Straight at *
  unfold On at k
  exact ⟨by linarith,by linarith⟩

theorem subpoint {x y z : X} (h : s.Straight x y) (hp : 0 < s.d x y)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) (a : s.d x z = t * s.d x y)
    (b : s.d z y = (1-t) * s.d x y) : s.p z - s.p x = t • (s.p y - s.p x) := by
  have on' : s.On x y z := by unfold On; rw [a,b]; ring
  obtain ⟨h₁,h₂⟩ := s.substraight h on'
  have e := equality_part n hp ht hu (h₁.trans a) (h₂.trans b)
    (by rw [sub_add_sub_cancel]; exact h)
  rw [sub_add_sub_cancel] at e
  rw [← neg_sub, e, ← smul_neg, neg_sub]

theorem small_scale {a b r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t*a < r ∧ t*b < r := by
  have low : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ab (c : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), t*c < r :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simpa)
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), t < 1 := gt_mem_nhds zero_lt_one
  exact (low.and ((hi.and ((ab a).and (ab b))).filter_mono nhdsWithin_le_nhds)).exists

/-- At a nonlabel two straight pieces of a shortest path give a single
straight piece. Scale both arms to the same small fraction. -/
theorem join {x y m : X} (hm : s.Interior m) (hx : 0 < s.d m x) (hy : 0 < s.d m y)
    (a : s.Straight m x) (b : s.Straight m y) (k : s.On x y m) : s.Straight x y := by
  obtain ⟨r,hr,chart⟩ := s.chart m hm
  obtain ⟨t,ht,hu,hx',hy'⟩ := small_scale (a := s.d m x) (b := s.d m y) hr
  obtain ⟨u,ha,hb⟩ := s.split m x t ht hu
  obtain ⟨v,hc,hd⟩ := s.split m y t ht hu
  have ea := s.subpoint a hx ht hu ha hb
  have eb := s.subpoint b hy ht hu hc hd
  have hl := chart u v (ha.trans_lt hx') (hc.trans_lt hy')
  have eq : s.p u - s.p v = t • (s.p x - s.p y) := by
    rw [← sub_sub_sub_cancel_right (s.p x) (s.p y) (s.p m), smul_sub, ← ea, ← eb,
      sub_sub_sub_cancel_right]
  rw [eq, G_smul, abs_of_pos ht] at hl
  unfold On at k
  rw [s.sym x m] at k
  have lt := s.tri x u y
  rw [s.sym x u] at lt
  apply le_antisymm (s.lower x y)
  apply le_of_mul_le_mul_left _ ht
  linarith [s.tri u v y, congrArg (t * ·) k]

end Surface
end Oct.Motion
