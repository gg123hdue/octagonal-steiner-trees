import OctLatticeClassification
import BridgeNative

/-!
Restore the original scale and orientation of a rigid unit drawing while retaining its complete edge multiset.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Bridge.Rooted

private def imageRod {X Y : Type} (f : X → Y) (h : X × X → Prop) :=
  fun z : Y × Y => ∃ e, h e ∧ (f e.1,f e.2) = z

private theorem image_segment {X Y : Type} (f : X → Y) (e : X × X) :
    imageRod f (Bridge.segment e) = Bridge.segment (f e.1,f e.2) := by
  funext z
  apply propext
  constructor
  · rintro ⟨p,h,rfl⟩
    rcases h with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨_,.inl rfl,rfl⟩
  exact ⟨_,.inr rfl,rfl⟩

variable {M J : Type} [Fintype M] [Fintype J] {T : Topology M J}
  {z : Node M J → ℝ × ℝ}

def restored (z : Node M J → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ)
    (i : Node M J) : Plane := ⟨v + t • z i⟩

/-- Undo the coordinate convention of the unit-disk classification. The output
uses the original leaf names and every original edge occurrence. -/
theorem restore (rigid : Rigid T z) (v : ℝ × ℝ) {t : ℝ} (pos : 0 < t) :
    ∃ b : Block, b.scale = t ∧ b.sites = univ.image (fun i => restored z v t (leaf i)) ∧
      ((T.net (restored z v t)).map Bridge.segment).Perm (b.rods.map Bridge.segment) := by
  obtain ⟨a,F,hF,eq⟩ := rigid
  obtain ⟨G,hG,k,_⟩ := hF.inverse
  let b : Block := ⟨v - t • G a,t,pos,G,hG⟩

  let f := b.place ∘ Plane.mk
  have back (i : Node M J) : f (a + F (z i)) = restored z v t i := by
    apply Plane.ext
    change v - t • G a + t • G (a + F (z i)) = v + t • z i
    rw [hG.add_eq,k _,smul_add]
    abel
  refine ⟨b,rfl,?_,?_⟩
  · have h := eq.marks.map f
    ext x
    rw [Block.sites,Six.terminals,Six.marks_id,← List.toFinset_map,List.map_map]
    change x ∈ (Bridge.RealGeometry.six.marks.map f).toFinset ↔ _
    rw [List.mem_toFinset,← h.mem_iff]
    simp [native,List.map_map,Function.comp_def,back]
  have h := eq.rods.map (imageRod f)
  simp only [native,Motion.Tree.net,List.map_map,Function.comp_def,image_segment,back] at h
  simpa only [Motion.Tree.net,Block.rods,push,Six.rods_id,List.map_map,
    Function.comp_def,show f = b.place ∘ Plane.mk from rfl] using h

end Assembly

end
end Oct.Lattice
