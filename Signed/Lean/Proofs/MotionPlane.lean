import MotionLeaves

/-! The disk inequality implies the planar inequality for arbitrary finite
networks, hence also their infimum. The spanning-tree metric uses *only*
the actual terminal type for the bottleneck closure. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Finset
open scoped Classical
namespace Oct.Motion.PlaneLift

def terminalPrice (s : Finset Plane) : ℝ :=
  price (planeDist (Subtype.val : ↥s → Plane)) univ

variable {a : ℝ} {s : Finset Plane} {K : List (Plane × Plane)}

theorem network_bound (ha : 0 ≤ a) (disk : DiskLower ↥s a)
    (net : Network s K) : a * terminalPrice s ≤ weight dist K := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simpa [terminalPrice,price] using travel.nonneg K
  obtain ⟨P,L,h,sites,le⟩ := extract net ne
  obtain ⟨x,hx⟩ := ne
  exact (via_leaves (f:=Subtype.val) ha disk h (fun i => sites i.val i.property)
    Subtype.val_injective ⟨x,hx⟩ univ).trans le

theorem plane_bound (ha : 0 ≤ a) (disk : DiskLower ↥s a) :
    a * terminalPrice s ≤ steiner dist s := by
  obtain ⟨L,h⟩ := exists_network s
  apply le_csInf (show (netCosts dist s).Nonempty from ⟨_,L,h,rfl⟩)
  rintro v ⟨K,k,rfl⟩
  exact network_bound ha disk k

/-- A formulation with a general finite index type, useful when labels
are prescribed and no reindexing through the planar set is convenient. -/
theorem indexed {I : Type} [Fintype I] [DecidableEq I]
    (ha : 0 ≤ a) (disk : DiskLower I a) {f : I → Plane} (hf : Function.Injective f) :
    a * price (planeDist f) univ ≤ steiner dist (univ.image f) := by
  obtain ⟨L,h⟩ := exists_network (univ.image f)
  apply le_csInf (show (netCosts dist (univ.image f)).Nonempty from ⟨_,L,h,rfl⟩)
  rintro v ⟨K,k,rfl⟩
  cases isEmpty_or_nonempty I with
  | inl emp => simpa [price] using travel.nonneg K
  | inr non =>
    obtain ⟨r⟩ := non
    have ne : (univ.image f).Nonempty := ⟨_,mem_image_of_mem _ (mem_univ r)⟩
    obtain ⟨P,N,g,sites,b⟩ := extract k ne
    exact (via_leaves ha disk g (fun i => sites _ (mem_image_of_mem _ (mem_univ i)))
      hf r univ).trans b

end Oct.Motion.PlaneLift
