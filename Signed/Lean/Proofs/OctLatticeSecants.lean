import OctLatticeWinding

/-!
A noncrossing pair of polygonal chains has zero secant winding on its parameter rectangle.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Wind

abbrev Edge := Vec × Vec

def Apart (e f : Edge) : Prop :=
  ∃ t : Vec, 0 < det t (f.1-e.1) ∧ 0 < det t (f.2-e.1) ∧
    0 < det t (f.1-e.2) ∧ 0 < det t (f.2-e.2)

def Separate (E F : List Edge) : Prop :=
  ∀ e ∈ E, ∀ f ∈ F, Apart e f

inductive Chain : Vec → Vec → List Edge → Prop
  | nil (a : Vec) : Chain a a []
  | cons {a b c : Vec} {E : List Edge} (h : Chain b c E) :
      Chain a c ((a,b)::E)

def see (p : Vec) (e : Edge) : ℤ := count (e.1-p) (e.2-p)

def view (p : Vec) (E : List Edge) : ℤ := (E.map (see p)).sum

def Visible (p : Vec) (E : List Edge) : Prop :=
  ∃ t : Vec, ∀ e ∈ E, 0 < det t (e.1-p) ∧ 0 < det t (e.2-p)

variable {a b c d p q t : Vec} {E F : List Edge} {e f : Edge}

theorem count_self (p : Vec) : count p p = 0 := by simp [count,flip]
theorem see_reverse (a b c : Vec) : count (a-c) (b-c) = count (c-a) (c-b) := by
  rw [← both_neg (a-c) (b-c),neg_sub,neg_sub]

theorem Apart.swap (h : Apart e f) : Apart f e := by
  obtain ⟨t,u,v,w,z⟩ := h
  have eq (x y : Vec) : det (-t) (x-y) = det t (y-x) := by
    rw [← neg_sub y x,det_neg]
  refine ⟨-t,?_,?_,?_,?_⟩ <;> rw [eq] <;> assumption

theorem Separate.swap (h : Separate E F) : Separate F E :=
  fun f hf e he => (h e he f hf).swap

theorem rectangle (h : Apart (a,b) (c,d)) :
    see a (c,d) + see d (a,b) = see b (c,d) + see c (a,b) := by
  obtain ⟨t,u,v,w,z⟩ := h
  unfold see
  rw [see_reverse a b d,see_reverse a b c,in_half u v z,add_comm (count (c-b) (d-b)),
    in_half u w z]

theorem Chain.side (path : Chain c d F) (h : ∀ f ∈ F, Apart (a,b) f) :
    view a F + see d (a,b) = view b F + see c (a,b) := by
  induction path with
  | nil => simp [view]
  | @cons x y z tail _ ih =>
    have first := rectangle (h (x,y) (by simp))
    have rest := ih (fun f hf => h f (by simp [hf]))
    simp only [view,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem Chain.grid (path : Chain a b E) (other : Chain c d F) (h : Separate E F) :
    view a F + view d E = view b F + view c E := by
  induction path with
  | nil => simp [view]
  | @cons x y z tail _ ih =>
    have first := other.side (h (x,y) (by simp))
    have rest := ih (fun e he => h e (by simp [he]))
    simp only [view,List.map_cons,List.sum_cons] at first rest ⊢
    omega

theorem Chain.half (path : Chain a b E)
    (h : ∀ e ∈ E, 0 < det t (e.1-p) ∧ 0 < det t (e.2-p)) :
    view p E = count (a-p) (b-p) := by
  induction path with
  | nil => simp [view,count_self]
  | @cons x y z tail rest ih =>
    have head := h _ (List.mem_cons_self)
    have alt := fun e he => h e (List.mem_cons_of_mem (x,y) he)
    have last : 0 < det t (z-p) := by
      clear ih
      have end_pos {a b : Vec} {E : List Edge} (r : Chain a b E)
          (u : 0 < det t (a-p))
          (v : ∀ e ∈ E, 0 < det t (e.1-p) ∧ 0 < det t (e.2-p)) :
          0 < det t (b-p) := by
        induction r with
        | nil => exact u
        | cons _ g => exact g (v _ List.mem_cons_self).2 (fun e h => v e (List.mem_cons_of_mem _ h))
      exact end_pos rest head.2 alt
    change see p (x,y) + view p tail = _
    rw [ih alt]
    exact in_half head.1 head.2 last

theorem Chain.visible (path : Chain a b E) (h : Visible p E) :
    view p E = count (a-p) (b-p) := by
  obtain ⟨_,ht⟩ := h
  exact path.half ht

def OpenTurn (x y : Vec) : Prop := ∃ t : Vec, 0 < det t x ∧ 0 < det t y

theorem transverse {x y : Vec} (ne : det x y ≠ 0) : OpenTurn x y := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨y-x,by unfold det at *; simp; linarith,by unfold det at *; simp; linarith⟩
  exact ⟨x-y,by unfold det at *; simp; linarith,by unfold det at *; simp; linarith⟩

theorem split_sum {x y : Vec} (h : OpenTurn x y) :
    count x (x+y) + count (x+y) y = count x y := by
  obtain ⟨t,a,b⟩ := h
  exact in_half a (by unfold det at *; simp; linarith) b

end Wind

end
end Oct.Lattice
