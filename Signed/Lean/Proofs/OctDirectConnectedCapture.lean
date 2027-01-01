import OctDirectCompact

/-! A single candidate contains every finite augmentation simultaneously.
No closedness assumption on the tested set enters this step. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset MeasureTheory
open scoped Classical ENNReal
variable {s : Finset Plane} {C : Set Plane}

theorem connected_capture (rule : FullRule) (many : 2 ≤ s.card) (attain : Exact s)
    (conn : IsConnected C) (sub : ↑s ⊆ C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s)) :
    ∃ D : Set Plane, StandardImage s D ∧ C ⊆ D := by
  obtain ⟨t,ht,test⟩ := Capture.finite_test (candidates s) C
  have eq := Capture.augment conn sub opt ht
  obtain ⟨_,sub',tree,_⟩ := plane_attains (s ∪ t)
  obtain ⟨L,k,w⟩ := tree_network tree
  obtain ⟨R,good⟩ := optimal_of_minimum travel (A:=s ∪ t) (K:=L)
    (fun _ hx _ hy => k _ (sub' hx) _ (sub' hy)) w
  have net : Network s R := fun _ a _ b => good.network _ (mem_union_left _ a) _ (mem_union_left _ b)
  have img := primary_trace rule many attain net (good.cost.trans eq) (fun _ m => good.distinct m)
  refine ⟨_,img,test _ (mem_candidates.mpr img) ?_⟩
  intro x hx
  obtain ⟨e,he,rfl|rfl⟩ := good.network.in_nodes (many.trans (card_le_card subset_union_left))
    (mem_union_right s hx)
  · exact ⟨_,he,Plane.chords.left _ _⟩
  exact ⟨_,he,Plane.chords.right _ _⟩

namespace CutImage
variable {x y z : Plane} {e f : Plane × Plane} {K : List (Plane × Plane)}

theorem along (h : z ∈ Plane.chords.join x y) : dist x z + dist z y = dist x y := by
  obtain ⟨t,⟨l,u⟩,rfl⟩ := h
  have a : Plane.segmentMap x y 0 = x := by ext <;> simp [Plane.segmentMap]
  have b : Plane.segmentMap x y 1 = y := by ext <;> simp [Plane.segmentMap]
  have left := Plane.segment_length x y 0 t
  have right := Plane.segment_length x y t 1
  rw [a,Real.dist_eq,abs_of_nonpos (by linarith)] at left
  rw [b,Real.dist_eq,abs_of_nonpos (by linarith)] at right
  rw [left,right];ring

theorem contact (h : Bridge.Rooted.Least dist s K)
    (he : e ∈ K) (hf : f ∈ K) (ne : e ≠ f)
    (pe : 0 < dist e.1 e.2) (pf : 0 < dist f.1 f.2)
    (m : z ∈ Plane.chords.join e.1 e.2) (n : z ∈ Plane.chords.join f.1 f.2) :
    (z = e.1 ∨ z = e.2) ∧ (z = f.1 ∨ z = f.2) := by
  have endpt {i j : Plane × Plane} (hi : i ∈ K) (hj : j ∈ K) (different : i ≠ j)
      (pj : 0 < dist j.1 j.2) (a : z ∈ Plane.chords.join i.1 i.2)
      (b : z ∈ Plane.chords.join j.1 j.2) : z = i.1 ∨ z = i.2 := by
    by_contra! bad
    have eq := along a
    exact h.separate hi hj different (by linarith [dist_pos.mpr bad.2])
      (by linarith [dist_pos.mpr bad.1.symm]) pj (along b).le
  exact ⟨endpt he hf ne pf m n,endpt hf he ne.symm pe n m⟩

end CutImage
end Oct.Direct

#print axioms Oct.Direct.connected_capture
#print axioms Oct.Direct.CutImage.contact
