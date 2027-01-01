import MotionTheorem
import MotionLift

/-! Boundary order, metric input and the canonical list of all active chords.
No choice of an active spanning tree or of a subset of levels is used. -/

set_option autoImplicit false
noncomputable section
open Filter Oct.MST
open scoped Topology
namespace Oct.Motion

variable {V : Type} [Fintype V]

/-- Geometric input for the rank argument. The boundary order is numbered
from zero in a single pass around the disk. The distance is allowed to be
defined arbitrarily outside the neighbourhood of interest. -/
structure Survey (V : Type) [Fintype V] (p : V → XY) where
  order : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, order i = x
  inject : ∀ i < Fintype.card V, ∀ j < Fintype.card V, order i = order j → i = j
  G : XY → ℝ
  d : (V → XY) → V → V → ℝ
  gauge : Gauge G
  nonneg : ∀ x y, 0 ≤ d p x y
  pos : ∀ x y, x ≠ y → 0 < d p x y
  near : ∀ x y, ContinuousAt (fun a => d a x y) p
  symmetric : ∀ᶠ a in 𝓝 p, ∀ x y, d a x y = d a y x
  lower : ∀ᶠ a in 𝓝 p, ∀ x y, G (a x - a y) ≤ d a x y
  straight : ∀ x y, x ≠ y → bottle (d p) x y = d p x y → G (p x - p y) = d p x y
  round : ∀ a i c j, a < i → i < c → c < j → j < Fintype.card V →
    bottle (d p) (order a) (order c) = d p (order a) (order c) →
    bottle (d p) (order i) (order j) = d p (order i) (order j) →
    Rounded (d p) (order a) (order i) (order c) (order j)

namespace Survey

variable {p : V → XY} (g : Survey V p)

def arcs : Arcs :=
  ((Finset.range (Fintype.card V)) ×ˢ (Finset.range (Fintype.card V))).filter
    (fun e => e.1 < e.2 ∧ bottle (g.d p) (g.order e.1) (g.order e.2) =
      g.d p (g.order e.1) (g.order e.2))

theorem member {i j : ℕ} : (i,j) ∈ g.arcs ↔ i < j ∧ j < Fintype.card V ∧
    bottle (g.d p) (g.order i) (g.order j) = g.d p (g.order i) (g.order j) := by
  simp only [arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => ⟨h.2.1, h.1.2, h.2.2⟩, fun h =>
    ⟨⟨h.1.trans h.2.1, h.2.1⟩, h.1, h.2.2⟩⟩

theorem distinct (e : ↥g.arcs) : g.order e.val.1 ≠ g.order e.val.2 := by
  obtain ⟨h,k,_⟩ := g.member.mp e.property
  exact fun e' => h.ne (g.inject _ (h.trans k) _ k e')

theorem complete (x y : V) (h : x ≠ y) (a : bottle (g.d p) x y = g.d p x y) :
    ∃ e : ↥g.arcs, Pair (g.order e.val.1) (g.order e.val.2) x y := by
  obtain ⟨i,hi,rfl⟩ := g.covers x
  obtain ⟨j,hj,rfl⟩ := g.covers y
  rcases lt_or_gt_of_ne (fun he => h (congrArg g.order he)) with ij | ji
  · exact ⟨⟨(i,j),g.member.mpr ⟨ij,hj,a⟩⟩, Or.inl ⟨rfl,rfl⟩⟩
  · have hs := g.symmetric.self_of_nhds
    have a' := (bottle_symm hs (g.order j) (g.order i)).trans (a.trans (hs _ _))
    exact ⟨⟨(j,i),g.member.mpr ⟨ji,hi,a'⟩⟩, Or.inr ⟨rfl,rfl⟩⟩

variable {W : Type} [AddCommGroup W] [Module ℝ W]
  (X : W →ₗ[ℝ] (V → XY)) (hi : Function.Injective X)

def frame : Frame V ↥g.arcs W where
  p := p
  X := X
  G := g.G
  D := g.d p
  d v t := g.d (p + t • X v)
  left e := g.order e.val.1
  right e := g.order e.val.2
  gauge := g.gauge
  injective := hi
  symm := g.symmetric.self_of_nhds
  nonneg := g.nonneg
  pos := g.pos
  zero v := by simp
  near v x y := by
    have h := (g.near x y).tendsto.comp (linear_path p (X v))
    simpa only [Function.comp_def, ContinuousAt, zero_smul, add_zero] using h
  symmetric v := (linear_path p (X v)).eventually g.symmetric
  lower v := by
    filter_upwards [(linear_path p (X v)).eventually g.lower] with t h x y
    have hh := h x y
    simp only [Pi.add_apply, Pi.smul_apply] at hh
    rw [smul_sub, sub_add_sub_comm]
    exact hh
  sep := g.distinct
  active e := (g.member.mp e.property).2.2
  straight e := g.straight _ _ (g.distinct e) (g.member.mp e.property).2.2
  covers := g.complete

def boundary : Boundary g.arcs (g.frame X hi) (Fintype.card V) where
  order := g.order
  covers := g.covers
  sorted _ h := (g.member.mp h).1
  bounded _ h := (g.member.mp h).2.1
  fst _ := rfl
  snd _ := rfl
  chart a i c j e f h k l := g.round a i c j h k l (g.member.mp f).2.1
    (g.member.mp e).2.2 (g.member.mp f).2.2

end Survey
end Oct.Motion
