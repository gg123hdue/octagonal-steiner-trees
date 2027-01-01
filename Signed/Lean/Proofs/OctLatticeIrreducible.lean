import OctLatticeProfile

/-!
Strict cut gaps on the positive lifted disk, including all labels outside the original marking.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Extremal (Split)
variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {s : Finset Plane} {m : ↥s → Label D}

namespace Profile
variable (h : Profile s D p m)
include h

theorem project (U : Finset ↥s) :
    steiner dist (U.image (Subtype.val : ↥s → Plane)) ≤ markedS D p (U.image m) := by
  obtain ⟨K,k,c,_⟩ := h.polygon.steiner_min p ((U.image m).image (asPoint D))
  have go : Network (U.image (Subtype.val : ↥s → Plane)) (push (develop D p) K) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have z := (k _ (mem_image_of_mem _ (mem_image_of_mem m ha))
      _ (mem_image_of_mem _ (mem_image_of_mem m hb))).push (develop D p)
    rwa [develop_vertex,develop_vertex,h.places,h.places] at z
  refine (steiner_le travel go).trans ?_
  have b : weight dist (push (develop D p) K) ≤ weight (pathDist D p) K :=
    weight_mono _ _ (fun e _ => (h.polygon.joined p e.1 e.2).chord)
  exact b.trans_eq c

omit h in
theorem preimage {L : Finset (Label D)} (sub : L ⊆ univ.image m) :
    ∃ U : Finset ↥s, U.image m = L := by
  refine ⟨univ.filter (fun i => m i ∈ L),?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hx).2
  intro hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hz)
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,rfl⟩

theorem split_marked (uncut : Uncut s) {i : Label D} {L R : Finset (Label D)}
    (a : Split (univ.image m) i L R) (hi : i ∈ univ.image m) :
    markedS D p (univ.image m) < markedS D p L + markedS D p R := by
  have c := a.join.trans (insert_eq_of_mem hi)
  obtain ⟨U,rfl⟩ := preimage (m:=m) (L:=L) (by rw [← c];exact subset_union_left)
  obtain ⟨W,rfl⟩ := preimage (m:=m) (L:=R) (by rw [← c];exact subset_union_right)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have split : Split univ j U W := by
    constructor
    · rw [insert_eq_of_mem hj]
      apply image_injective h.marks
      rwa [image_union]
    · apply image_injective h.marks
      rw [image_inter _ _ h.marks,image_singleton,a.joint]
    · rw [← card_image_of_injective U h.marks]
      exact a.two_left
    · rw [← card_image_of_injective W h.marks]
      exact a.two_right
  have low := uncut split
  rw [original_sites] at low
  rw [h.cost]
  exact low.trans_le (add_le_add (h.project U) (h.project W))

theorem split_unmarked (eq : Exact s) (ne : s.Nonempty) {i : Label D}
    {L R : Finset (Label D)} (a : Split (univ.image m) i L R) (hi : i ∉ univ.image m) :
    markedS D p (univ.image m) < markedS D p L + markedS D p R := by
  have up := MST.bottle_ultra (h.polygon.label_symm p)
  have pos (u v : Label D) (n : u ≠ v) : 0 < labelDist D p u v := by
    refine lt_of_le_of_ne ((h.polygon.travel _).nn _ _) ?_
    exact fun e => n (Extremal.asPoint_injective _ ((h.polygon.dist_zero h.positive _ _).mp e.symm))
  have full : (univ.image m).Nonempty :=
    ⟨m ⟨ne.choose,ne.choose_spec⟩, mem_image_of_mem _ (mem_univ _)⟩
  have inc := MST.mark_strict up full (x:=i)
    (fun u hu => MST.bottle_positive pos (fun e => hi (e.symm ▸ hu)))
  have low := mul_lt_mul_of_pos_left (inc.trans_le (a.bill up)) alpha_pos
  rw [mul_add] at low
  rw [h.equality eq]
  exact low.trans_le (add_le_add
    (Oct.marked_disk h.polygon (h.positive.valid h.polygon) L)
    (Oct.marked_disk h.polygon (h.positive.valid h.polygon) R))

theorem uncut (e : Exact s) (u : Uncut s) (ne : s.Nonempty) :
    Extremal.Uncut (pathDist D p) (asPoint D) (univ.image m) := by
  intro i L R split
  by_cases hi : i ∈ univ.image m
  · exact h.split_marked u split hi
  exact h.split_unmarked e ne split hi

theorem clear (e : Exact s) (u : Uncut s) (ne : s.Nonempty) :
    Extremal.Clear D (univ.image m) (fun i => (p i).pt) :=
  h.uncut e u ne

end Profile

end Assembly

end
end Oct.Lattice
