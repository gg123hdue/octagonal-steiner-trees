import MotionRegion

/-! A continuous sign test without an interior zero has the same
weak sign on the whole triangular region. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace Oct.Motion

namespace Fiber
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {K L : Set X} {f : X → Y} {x : X}

omit [TopologicalSpace Y] in
theorem restrict_chart (c : Chart K f x) (s : L ⊆ K) : Chart L f x := by
  obtain ⟨U,hu,h⟩ := c
  exact ⟨U,hu,h.mono (show L ∩ U ⊆ K ∩ U from fun _ h => ⟨s h.1,h.2⟩)⟩

theorem restrict_open (c : OpenAt K f x) (u : L ∈ 𝓝 x) : OpenAt (K ∩ L) f x := by
  intro A ha
  rw [Set.inter_assoc]
  exact c _ (inter_mem u ha)
end Fiber

namespace Tile.Region
variable {X : Type} [TopologicalSpace X] [T2Space X] {K E : Set X}
  {f : X → XY} {d : Tile} {x : X}

theorem constant_sign (h : d.Region K E f) (F : X → ℝ) (cont : Continuous F)
    (never : ∀ z ∈ K, z ∉ E → F z ≠ 0)
    (hx : x ∈ K) (out : x ∉ E) (sign : 0 ≤ F x) :
    ∀ z ∈ K, 0 ≤ F z := by
  let S := {z | 0 ≤ F z}
  have c : IsClosed S := isClosed_le continuous_const cont
  have cut : d.Region (K ∩ S) E f := by
    refine ⟨h.compact.inter_right c,h.cont,fun y hy => h.side y hy.1,
      h.faithful.mono (show (K ∩ S) ∩ E ⊆ K ∩ E from fun _ a => ⟨a.1.1,a.2⟩),
      fun y hy a => Fiber.restrict_chart (h.charts y hy.1 a) Set.inter_subset_left,?_⟩
    intro z hz he
    apply Fiber.restrict_open (h.openMap z hz.1 he)
    have pos := lt_of_le_of_ne (show 0 ≤ F z from hz.2) (never z hz.1 he).symm
    exact (cont.tendsto z).eventually (Ici_mem_nhds pos)
  intro z hz
  obtain ⟨y,⟨hy,k⟩,e⟩ := cut.onto ⟨x,⟨hx,sign⟩,out⟩ (h.bounded hz)
  have eq := h.injective hy hz e
  subst y
  exact k

end Tile.Region
end Oct.Motion
