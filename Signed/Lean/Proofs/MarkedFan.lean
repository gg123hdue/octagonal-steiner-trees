import MarkedFanStart
import MarkedBendStep

/-!
An exact inductive representation of the fan. Freshness of the first
neighbour relative to the tail is the combinatorial separator property
used later for arbitrary finite itineraries.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D L R : Complex V} {p : V → Plane}
  {q a b c : V}

inductive Fan (p : V → Plane) (q : V) : Complex V → V → V → V → ℝ → Prop
  | one {a b : V} (pos : 0 < turn (p q) (p a) (p b)) :
    Fan p q {tri q a b} a b b (dist (p a) (p b))
  | more {F : Complex V} {a b c z : V} {d : ℝ} (pos : 0 < turn (p q) (p a) (p b))
      (bend : turn (p a) (p b) (p c) ≤ 0) (fresh : a ∉ vertices F)
      (tail : Fan p q F b c z d) :
    Fan p q (insert (tri q a b) F) a b z (dist (p a) (p b) + d)

theorem Fork.smaller_left (h : Fork D q a b L R) (ab : a ≠ b) :
    (vertices L).card < (vertices D).card := by
  exact lt_of_le_of_lt (card_le_card (by rw [h.left.support]; exact subset_union_right))
    (h.shorter ab)

theorem Fork.only_left (h : Fork D q a b L R) (qb : q≠b) :
    spokes D q = insert (tri q a b) (spokes L q) := by
  have no : q ∉ vertices R := by
    have z := h.swap.miss qb
    rw [h.right.support] at z
    exact fun e => z (mem_union_right _ e)
  ext t
  rw [h.cover]
  simp only [spokes,mem_filter,mem_insert,mem_union]
  have hd : q ∈ tri q a b := by simp [tri]
  have f : t ∈ R → q ∉ t := fun k u => no (in_vertices k u)
  grind

theorem Fork.tail (h : Fork D q a b L R) (g : Polygon D) (r : Ray D p q a b)
    (pos : Positive D p) (ne : L ≠ ∅) :
    Polygon L ∧ Positive L p ∧ Rim L {q,b} ∧ ∃ c, Ray L p q b c := by
  obtain ⟨gl,t,ht,sub⟩ := h.left.resolve_left ne
  obtain ⟨_,qb,ab⟩ := turn_ne p r.area
  have outside : tri q a b ∉ L := by
    intro f
    apply h.miss ab
    rw [h.left.support]
    exact mem_union_right _ (in_vertices f (by simp [tri]))
  have left : Positive L p := by
    apply (pos.valid g |>.restrict h.sub.1).positive gl
    exact fun t k => pos.not_flat g t (h.sub.1 k)
  have side : ({q,b} : Finset V) ⊆ tri q a b := by
    rw [tri_tail,← tri_ends]
    exact subset_insert _ _
  have rim : Rim L {q,b} := by
    refine ⟨t,ht,sub,?_⟩
    intro z hz edge
    rcases g.mesh.edge _ (by simp [qb]) t (h.sub.1 ht) _ r.face z (h.sub.1 hz) sub side edge
      with e|e|e
    · exact (outside (e ▸ ht)).elim
    · exact e.symm
    · exact (outside (e.symm ▸ hz)).elim
  obtain ⟨c,rfl⟩ := tip (gl.card _ ht) sub qb
  have next := r.after g pos (h.sub.1 ht) (fun e => outside (e ▸ ht))
  exact ⟨gl,left,rim,c,ht,next.area⟩

theorem fan_of_rim (D : Complex V) {a b : V} (g : Polygon D) (pos : Positive D p)
    (r : Ray D p q a b) (rim : Rim D {q,a}) (h : LeftFree D p q) :
    ∃ z d, Fan p q (spokes D q) a b z d := by
  obtain ⟨L,R,k⟩ := g.fork r.face rim
  obtain ⟨_,qb,ab⟩ := turn_ne p r.area
  rw [k.only_left qb]
  by_cases n : L=∅
  · rw [n,show spokes (∅ : Complex V) q = ∅ by simp [spokes]]
    exact ⟨_,_,.one r.area⟩
  obtain ⟨gl,pl,rim',c,u⟩ := k.tail g r pos n
  obtain ⟨z,d,tail⟩ := fan_of_rim L gl pl u rim' (h.restrict k.sub.1)
  have fresh : a ∉ vertices (spokes L q) := by
    intro m
    apply k.miss ab
    rw [k.left.support]
    exact mem_union_right _ (vertex_mono (filter_subset _ _) m)
  exact ⟨_,_,.more r.area (h a b c r (u.extendTo k.sub.1)) fresh tail⟩
termination_by (vertices D).card
decreasing_by exact k.smaller_left ab

end Oct.Marked
