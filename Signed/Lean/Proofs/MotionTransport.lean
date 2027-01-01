import MotionOct
import MotionCover

/-! A continuous coordinate-preserving map between two meshes is
nonexpanding for every ambient metric making ordinary affine segments
constant-speed geodesics. This uses the actual finite-face infimum. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion
variable {E : Type} [PseudoMetricSpace E]

def SegmentMetric (φ : XY → E) : Prop :=
  ∀ x y : XY, ∀ s t : ℝ, s ≤ t →
    dist (φ (mix s x y)) (φ (mix t x y)) = (t-s) * dist (φ x) (φ y)

theorem oct_segments : SegmentMetric Plane.mk := by
  intro x y s t h
  rw [Plane.dist_def,Plane.dist_def]
  change N (mix s x y - mix t x y) = (t-s)*N (x-y)
  rw [show mix s x y - mix t x y = (t-s) • (x-y) by unfold mix;module,
    N_smul,abs_of_nonneg (sub_nonneg.mpr h)]

theorem smooth_segments (n : ℕ) :
    SegmentMetric (fun x => Oct.Rounded.ofPlane n (Plane.mk x)) := by
  intro x y s t h
  change G n (mix s x y - mix t x y) = (t-s)*G n (x-y)
  rw [show mix s x y - mix t x y = (t-s) • (x-y) by unfold mix;module,
    G_smul,abs_of_nonneg (sub_nonneg.mpr h)]

namespace Mesh

variable {V : Type} [DecidableEq V] [Finite V] (T : Mesh V) (p : V → XY)
  (φ : XY → E) (g : SegmentMetric φ) {x y : T.Pt} {f : Face T.faces}

abbrev travelDist (x y : T.Pt) := intrinsic (panel T.faces) (φ ∘ T.coords p) x y

omit [Finite V] in
theorem available (x y : T.Pt) : Joined (panel T.faces) (φ ∘ T.coords p) x y :=
  (T.polygon.joined (placement p) x y).changeDev _

omit [Finite V] in
theorem segment_path (hx : x ∈ panel T.faces f) (hy : y ∈ panel T.faces f) :
    ∃ u : ℝ → T.Pt, ContinuousOn u (Set.Icc (0:ℝ) 1) ∧ u 0 = x ∧ u 1 = y ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, T.coords p (u t) = mix t (T.coords p x) (T.coords p y) := by
  have a (t : ℝ) : ∃ z : T.Pt, t ∈ Set.Icc (0:ℝ) 1 →
      z.val = mix t x.val y.val ∧ T.coords p z = mix t (T.coords p x) (T.coords p y) := by
    by_cases h : t ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨z,_,hz⟩ := T.blend p h.1 h.2 hx hy
      exact ⟨z,fun _ => hz⟩
    exact ⟨x,fun k => (h k).elim⟩
  choose u h using a
  refine ⟨u,?_,Subtype.ext (by simpa [mix] using (h 0 ⟨le_rfl,zero_le_one⟩).1),
    Subtype.ext (by simpa [mix] using (h 1 ⟨zero_le_one,le_rfl⟩).1),fun t ht => (h t ht).2⟩
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have c : Continuous (fun t : ℝ => mix t x.val y.val) := by unfold mix;fun_prop
  exact c.continuousOn.congr (fun t ht => (h t ht).1)

include g in
theorem continuous_segment {u : ℝ → T.Pt} {a b : XY}
    (hc : ContinuousOn u (Set.Icc (0:ℝ) 1))
    (dev : ∀ t ∈ Set.Icc (0:ℝ) 1, T.coords p (u t) = mix t a b) :
    T.travelDist p φ (u 0) (u 1) ≤ dist (φ a) (φ b) := by
  let P := fun s t : ℝ => T.travelDist p φ (u s) (u t) ≤ (t-s)*dist (φ a) (φ b)
  have step (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) 1 → (t < s → P t s) ∧ (s < t → P s t) := by
    filter_upwards [eventually_nhdsWithin_iff.mp
      ((hc s hs).eventually (T.star_near (u s)))] with t h ht
    obtain ⟨f,hf⟩ := panel_cover (u t)
    have sf := T.star_cover (h ht) hf
    constructor
    · intro lt
      unfold P travelDist
      rw [intrinsic_same_face f hf sf,Function.comp_apply,Function.comp_apply,
        dev t ht,dev s hs,g _ _ t s lt.le]
    · intro lt
      unfold P travelDist
      rw [intrinsic_same_face f sf hf,Function.comp_apply,Function.comp_apply,
        dev s hs,dev t ht,g _ _ s t lt.le]
  have join (s t : ℝ) (_ : 0 < s) (_ : s < t) (_ : t ≤ 1) (a : P 0 s) (b : P s t) :
      P 0 t := by
    apply ((T.available p φ (u 0) (u s)).triangle (T.available p φ (u s) (u t))).trans
    exact (add_le_add a b).trans (le_of_eq (by ring))
  simpa only [P,sub_zero,one_mul] using close_chain P step join

variable (U : Mesh V) (F : T.Pt → U.Pt)
  (hc : Continuous F) (dev : ∀ x, U.coords p (F x) = T.coords p x)

include g hc dev in
theorem panel_nonexpanding (hx : x ∈ panel T.faces f) (hy : y ∈ panel T.faces f) :
    U.travelDist p φ (F x) (F y) ≤ dist (φ (T.coords p x)) (φ (T.coords p y)) := by
  obtain ⟨u,c,h₁,h₂,eq⟩ := T.segment_path p hx hy
  have v := U.continuous_segment p φ g (hc.comp_continuousOn c)
    (fun t ht => (dev (u t)).trans (eq t ht))
  simpa only [Function.comp_apply,h₁,h₂] using v

include g hc dev in
theorem nonexpanding (x y : T.Pt) : U.travelDist p φ (F x) (F y) ≤ T.travelDist p φ x y := by
  apply (T.available p φ x y).lower
  intro l r route
  induction route with
  | nil => simp [travelDist]
  | @step x z y l r i a b _ ih =>
    exact ((U.available p φ (F x) (F z)).triangle (U.available p φ (F z) (F y))).trans
      (add_le_add (T.panel_nonexpanding p φ g U F hc dev a b) ih)

include hc dev in
theorem oct_le (x y : T.Pt) : U.oct p (F x) (F y) ≤ T.oct p x y :=
  T.nonexpanding p _ oct_segments U F hc dev x y

end Mesh
end Oct.Motion
