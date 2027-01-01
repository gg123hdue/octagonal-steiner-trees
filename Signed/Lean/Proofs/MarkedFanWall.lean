import MarkedEnter

/-! Directed chain lines in a right-turning fan. Normalized adjacent
line functionals differ by a multiple of the shared radial determinant. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {F : Complex V} {U : Finset V}
    {p : V → Plane} {q a b c z : V} {d : ℝ}

theorem hinge_turn (Q A B C X : Plane) :
    turn A B X * turn Q B C - turn B C X * turn Q A B =
      turn A B C * turn Q B X := by
  simp [turn,Lattice.det]
  ring

theorem turn_next {Q A B C X : Plane} (l : 0 < turn Q A B) (r : 0 < turn Q B C)
    (h : turn A B C ≤ 0) (e : 0 < turn Q B X) (k : turn B C X ≤ 0) :
    turn A B X ≤ 0 := by
  apply nonpos_of_mul_nonpos_left _ r
  linarith only [hinge_turn Q A B C X,mul_nonpos_of_nonpos_of_nonneg h e.le,
    mul_nonpos_of_nonpos_of_nonneg k l.le]

theorem turn_prev {Q A B C X : Plane} (l : 0 < turn Q A B) (r : 0 < turn Q B C)
    (h : turn A B C ≤ 0) (e : 0 < turn Q X B) (k : turn A B X ≤ 0) :
    turn B C X ≤ 0 := by
  apply nonpos_of_mul_nonpos_left _ l
  have w : turn Q B X ≤ 0 := by rw [turn_tail];exact neg_nonpos.mpr e.le
  linarith only [hinge_turn Q A B C X,mul_nonneg_of_nonpos_of_nonpos h w,
    mul_nonpos_of_nonpos_of_nonneg k r.le]

private theorem first_face {x : V} (k : x ∈ tri q a b) (ne : x ≠ q) :
    x=a ∨ x=b := by simpa [tri,ne] using k

private theorem small_fan {x : V} (h : x ∈ vertices (insert (tri q a b) F)) (ne : x≠q) :
    x=a ∨ x=b ∨ x ∈ vertices F := by
  obtain ⟨s,k,m⟩ := mem_vertices.mp h
  rcases mem_insert.mp k with rfl|f
  · exact (first_face m ne).imp_right Or.inl
  exact Or.inr (Or.inr (in_vertices f m))

namespace Fan

theorem line_front (h : Fan p q F a b z d)
    (s : Sector U p q) (sub : vertices F ⊆ U) (x : V) (hx : x ∈ vertices F) (ne : x ≠ q) :
    (x=a ∨ 0 < turn (p q) (p a) (p x)) ∧ turn (p a) (p b) (p x) ≤ 0 := by
  induction h with
  | @one a b k =>
    obtain ⟨_,m,hx⟩ := mem_vertices.mp hx
    rw [mem_singleton.mp m] at hx
    rcases first_face hx ne with rfl|rfl
    · exact ⟨Or.inl rfl,by simp [turn,Lattice.det]⟩
    · exact ⟨Or.inr k,by simp [turn,Lattice.det,mul_comm]⟩
  | @more F a b c z d k bend _ tail ih =>
    have rest : vertices F ⊆ U := (vertex_mono (subset_insert _ _)).trans sub
    have head : Ray (insert (tri q a b) F) p q a b := ⟨mem_insert_self _ _,k⟩
    rcases small_fan hx ne with rfl|rfl|u
    · exact ⟨Or.inl rfl,by simp [turn,Lattice.det]⟩
    · exact ⟨Or.inr k,by simp [turn,Lattice.det,mul_comm]⟩
    obtain ⟨rfl|p1,p2⟩ := ih rest u
    · exact ⟨Or.inr k,by simp [turn,Lattice.det,mul_comm]⟩
    exact ⟨Or.inr (s a (sub head.labels.2.1) b (sub head.labels.2.2) x (sub hx) k p1),
      turn_next k tail.head.area bend p1 p2⟩

theorem supports (h : Fan p q F a b z d)
    (s : Sector U p q) (sub : vertices F ⊆ U) {f : Finset V} (hf : f ∈ F) :
    ∃ i j, f = tri q i j ∧ 0 < turn (p q) (p i) (p j) ∧
      (∀ x ∈ vertices F, x ≠ q → turn (p i) (p j) (p x) ≤ 0) ∧
      ∀ x ∈ U, 0 < turn (p q) (p x) (p a) → turn (p a) (p b) (p x) ≤ 0 →
        turn (p i) (p j) (p x) ≤ 0 := by
  induction h with
  | @one a b k =>
    exact ⟨a,b,mem_singleton.mp hf,k,
      fun x hx ne => ((Fan.one k).line_front s sub x hx ne).2,fun _ _ _ e => e⟩
  | @more F a b c z d k bend fresh tail ih =>
    rcases mem_insert.mp hf with h|m
    · exact ⟨a,b,h,k,fun x hx ne =>
        ((Fan.more k bend fresh tail).line_front s sub x hx ne).2,fun _ _ _ e => e⟩
    have rest : vertices F ⊆ U := (vertex_mono (subset_insert _ _)).trans sub
    have head : Ray (insert (tri q a b) F) p q a b := ⟨mem_insert_self _ _,k⟩
    have h1 := sub head.labels.2.1
    have h2 := sub head.labels.2.2
    obtain ⟨i,j,eq,pos,w,prior⟩ := ih rest m
    refine ⟨i,j,eq,pos,?_,?_⟩
    · intro x hx ne
      rcases small_fan hx ne with rfl|rfl|f
      · exact prior _ h1 k (by rw [turn_rotate];exact bend)
      · exact w _ tail.head.labels.2.1 ne
      exact w _ f ne
    intro x hx u v
    have e := s x hx a h1 b h2 u k
    exact prior _ hx e (turn_prev k tail.head.area bend e v)

end Fan
end Oct.Marked
