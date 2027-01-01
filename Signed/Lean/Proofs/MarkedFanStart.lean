import MarkedSector

/-!
The fan starts at a boundary ray. The proof uses a strict predecessor
count. The disk is abstract and the development may overlap elsewhere.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
  {q a b c : V} {t : Finset V}

theorem turn_tail (x y z : Plane) : turn x z y = -turn x y z := by
  rw [← turn_rotate,turn_rev,turn_rotate]

theorem tip (ht : t.card=3) (e : ({q,a} : Finset V) ⊆ t) (ne : q≠a) :
    ∃ c, t = tri q a c := by
  have ct : ({q,a} : Finset V).card + 1 = t.card := by rw [ht];simp [ne]
  obtain ⟨c,_,eq⟩ := exists_eq_insert_iff.mpr ⟨e,ct⟩
  exact ⟨c,eq.symm.trans (tri_ends _ _ _)⟩

theorem Positive.ray (h : Positive D p) (g : Polygon D) (hq : q ∈ vertices D) :
    ∃ a b, Ray D p q a b := by
  obtain ⟨t,ht,k⟩ := mem_vertices.mp hq
  have count : (t.erase q).card = 2 := by rw [card_erase_of_mem k,g.card _ ht]
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp count
  have rep : t = tri q a b := by rw [← insert_erase k,eq]; rfl
  subst t
  rcases lt_trichotomy 0 (turn (p q) (p a) (p b)) with s|s|s
  · exact ⟨a,b,ht,s⟩
  · exact (h.not_flat g _ ht ⟨_,_,_,rfl,s.symm⟩).elim
  · exact ⟨b,a,by rw [tri_tail];exact ht,by rw [turn_tail];exact neg_pos.mpr s⟩

theorem Ray.before (r : Ray D p q a b) (g : Polygon D) (pos : Positive D p)
    (k : tri q a c ∈ D) (ne : tri q a c ≠ tri q a b) : Ray D p q c a := by
  refine ⟨by rw [tri_tail];exact k,?_⟩
  rw [turn_tail,neg_pos]
  rcases lt_trichotomy 0 (turn (p q) (p a) (p c)) with s|s|s
  · exact (ne (pos.no_overlap g k r.face s r.area)).elim
  · exact (pos.not_flat g _ k ⟨_,_,_,rfl,s.symm⟩).elim
  · exact s

theorem Ray.after (r : Ray D p q a b) (g : Polygon D) (pos : Positive D p)
    (k : tri q b c ∈ D) (ne : tri q b c ≠ tri q a b) : Ray D p q b c := by
  have old : Ray D p b q a :=
    ⟨by rw [← tri_shift];exact r.face,by rw [← turn_rotate];exact r.area⟩
  have next := old.before (c:=c) g pos (by rw [tri_switch];exact k)
    (by rw [tri_switch q b c,← tri_shift b q a];exact ne)
  exact ⟨k,by rw [← turn_rotate];exact next.area⟩

theorem Sector.start (s : Sector (vertices D) p q) (g : Polygon D) (h : Positive D p)
    (hq : q ∈ vertices D) : ∃ a b, Ray D p q a b ∧ Rim D {q,a} := by
  let U := (vertices D).filter fun a => ∃ b, Ray D p q a b
  let prev := fun a => (vertices D).filter fun c => 0 < turn (p q) (p c) (p a)
  obtain ⟨x,y,xy⟩ := h.ray g hq
  have ne : U.Nonempty := ⟨x,mem_filter.mpr ⟨xy.labels.2.1,y,xy⟩⟩
  obtain ⟨a,ha,least⟩ := U.exists_min_image (fun a => (prev a).card) ne
  obtain ⟨ka,b,r⟩ := mem_filter.mp ha
  refine ⟨a,b,r,_,r.face,by rw [← tri_ends];exact subset_insert _ _,?_⟩
  intro t ht e
  by_contra diff
  obtain ⟨c,rfl⟩ := tip (g.card _ ht) e (turn_ne p r.area).1
  have old := r.before g h ht diff
  have kc := old.labels.2.1
  have lt : prev c ⊂ prev a := by
    constructor
    · intro z hz
      obtain ⟨kz,v⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨kz,s z kz c kc a ka v old.area⟩
    · intro sub
      have zz := (mem_filter.mp (sub (mem_filter.mpr ⟨kc,old.area⟩))).2
      exact (turn_ne p zz).2.2 rfl
  exact (not_le.mpr (card_lt_card lt)) (least _ (mem_filter.mpr ⟨kc,a,old⟩))

end Oct.Marked
