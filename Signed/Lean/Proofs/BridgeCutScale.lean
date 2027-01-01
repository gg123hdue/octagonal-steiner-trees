import BridgeCutCount
import BridgeBeamRaw
/-! Recover a normalized component on the same labelled disk, with no imposed coordinate cap. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

open Oct.Extremal (Dilate)
open Finset

theorem Part.align_start (P : Part A M) (m : Option M) (g : Node M J → A.Pt)
    (many : 2 ≤ Fintype.card P.I) :
    P.align m g (some P.start) = P.site (some P.start) := by
  obtain ⟨k,eq⟩ := station_exists P.tree many
  have key : P.start = .inr k := eq
  rw [key]
  rfl

variable [Fintype M] {P : Part A M}

def Part.focus (P : Part A M) (a : Option M ↪ V) (m : Option M) (p : V → XY) :=
  fun i => P.weight⁻¹ • (p i - p (a m))

def Component.labels (f : Component T A a p t l g m x u P) : Option P.I ↪ V :=
  ⟨a ∘ P.pin m,a.injective.comp (f.pin_injective f.away)⟩

variable (f : Component T A a p t l g m x u P)
include f

theorem Component.anchor_set : anchors A f.labels = (insert m P.names).image (A.idx ∘ a) := by
  rw [←P.pin_image m,anchors,Oct.Arbor.endsAt,image_image,image_image]
  rfl

theorem Component.positive : 0 < P.weight := f.weight_pos f.initial

theorem Component.total : (∑ e, (P.weight⁻¹ • P.len) e) = 1 := by
  simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
  exact inv_mul_cancel₀ f.positive.ne'

omit [Fintype M] f in
theorem Part.focus_dilate (P : Part A M) (a : Option M ↪ V) (m : Option M) (p : V → XY) :
    Dilate P.weight⁻¹ p (P.focus a m p) :=
  ⟨p (a m),fun _ => rfl⟩

theorem Component.normalize [Fintype J] (h : Frozen T A a p t l g) (distinct : separated A p g) :
    Separate P.tree A f.labels (P.focus a m p) t (P.weight⁻¹ • P.len) (P.align m g) := by
  have pos := inv_pos.mpr f.positive
  have dilate := P.focus_dilate a m p
  have arms : Beams P.tree A (P.focus a m p) t (P.align m g) (P.weight⁻¹ • P.len) :=
    fun e => (f.aligned f.base e).scale pos dilate
  have base (i : Option P.I) : g (leaf (P.pin m i)) = A.atLabel (f.labels i) :=
    h.toFixed.placed _
  have mark (i : Option P.I) : P.align m g (leaf i) = A.atLabel (f.labels i) :=
    (P.align_leaf m g i).trans (base i)
  have zero : P.focus a m p (f.labels none) = 0 := by
    change P.weight⁻¹ • (p (a m) - p (a m)) = 0
    rw [sub_self,smul_zero]
  refine ⟨arms.fix mark zero,h.lo,h.hi,fun i => (arms i).1,f.total,dilate.valid h.valid,
    ?_,?_,?_⟩
  · rw [rescale_price A.polygon pos dilate,f.anchor_set,mul_left_comm]
    have level := f.level
    unfold cutPrice at level
    rw [level,inv_mul_cancel₀ f.positive.ne']
  · intro i k ne
    rw [←base,←base,cut_scale_oct A pos dilate]
    exact mul_pos pos (distinct _ _ ((f.pin_injective f.away).ne ne))
  · intro j i
    rw [←base,cut_scale_oct A pos dilate]
    exact mul_pos pos (f.free _ _)

theorem Component.first_site : P.align m g (some P.start) = g u.root :=
  (P.align_start m g (le_trans (by decide : 2 ≤ 5) f.many)).trans f.next

theorem Component.name_in (i : P.I) : P.name i ∈ u.marks :=
  Limb.in_owners.mp (f.belongs (P.has i))

end Oct.Bridge.Rooted
