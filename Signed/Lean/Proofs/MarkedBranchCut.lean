import MarkedTreeSize

/-!
Removing one optimal edge partitions the remaining network by an
arbitrary cut separating its ends. Restricting edge predicates to one
side gives a proof of connectivity of the marks to that endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Bridge.Rooted
open scoped Classical
variable {X : Type*} {d : X → X → ℝ} {A : Finset X}
  {K L R : List (X × X)} {x y : X} {P : X → Prop}

structure Branch (A : Finset X) (x : X) (P : X → Prop) (L : List (X × X)) : Prop where
  starts : P x
  side : ∀ e ∈ L, P e.1 ∧ P e.2
  marked : ∃ a ∈ A, P a
  reach : ∀ a ∈ A, P a → Linked L x a

theorem Branch.of_cut (net : Network A ((x,y)::K)) (a : P x) (b : ¬ P y)
    (perm : K.Perm (L ++ R))
    (all : ∀ e ∈ L, P e.1 ∧ P e.2) (none : ∀ e ∈ R, ¬ P e.1 ∧ ¬ P e.2)
    (left : ∃ i ∈ A, P i) (right : ∃ i ∈ A, ¬ P i) : Branch A x P L := by
  obtain ⟨j,hj,nj⟩ := right
  refine ⟨a,all,left,?_⟩
  intro i hi pi Q q
  let U (z : X) := if P z then Q z else Q x
  have c : ∀ e ∈ (x,y)::K, U e.1 ↔ U e.2 := by
    intro e he
    rcases List.mem_cons.mp he with rfl|m
    · simp [U,b]
    · rcases List.mem_append.mp (perm.mem_iff.mp m) with l|r
      · obtain ⟨u,v⟩ := all _ l
        simpa only [U,ite_eq_left u,ite_eq_left v] using q _ l
      · obtain ⟨u,v⟩ := none _ r
        simp [U,u,v]
  simpa only [U,ite_eq_right nj,ite_eq_left pi] using net j hj i hi U c

theorem Optimal.branches (h : Optimal d A ((x,y)::K)) (pos : 0 < d x y) :
    ∃ P : X → Prop, ∃ L R, K.Perm (L ++ R) ∧ Branch A x P L ∧ Branch A y (fun z => ¬ P z) R := by
  let P : X → Prop := Linked K x
  have a : P x := fun _ _ => Iff.rfl
  have b : ¬ P y := h.opens
  obtain ⟨i,hi,j,hj,u,v⟩ := h.least.cut pos
  have left : ∃ i ∈ A, P i := ⟨i,hi,u⟩
  have right : ∃ i ∈ A, ¬ P i := ⟨j,hj,fun k => b (k.trans v.symm)⟩
  let L := K.filter (fun e => decide (P e.1))
  let R := K.filter (fun e => !decide (P e.1))
  have perm : K.Perm (L ++ R) := (List.filter_append_perm _ K).symm
  have l (e) (he : e ∈ L) : P e.1 ∧ P e.2 := by
    obtain ⟨k,s⟩ := List.mem_filter.mp he
    have k' : P e.1 := of_decide_eq_true s
    exact ⟨k',k'.trans (linked_edge k)⟩
  have r (e) (he : e ∈ R) : ¬ P e.1 ∧ ¬ P e.2 := by
    obtain ⟨k,s⟩ := List.mem_filter.mp he
    have k' : ¬ P e.1 := by simpa using s
    exact ⟨k',fun z => k' (z.trans (linked_edge k).symm)⟩
  exact ⟨P,L,R,perm,Branch.of_cut h.network a b perm l r left right,
    Branch.of_cut (P:=fun i => ¬ P i) h.swap.network b (not_not.mpr a)
      (perm.trans List.perm_append_comm) r (by simpa using l) right (by simpa using left)⟩

theorem Branch.joins {z : X} {B : Finset X} (h : Branch A x P L)
    (good : ∀ a ∈ B, a=z ∨ (a ∈ A ∧ P a)) : Network B ((x,z)::L) := by
  have meet (a) (ha : a ∈ B) : Linked ((x,z)::L) x a := by
    rcases good a ha with rfl|⟨k,t⟩
    · exact linked_edge List.mem_cons_self
    · exact (h.reach _ k t).mono (fun _ m => List.mem_cons_of_mem _ m)
  exact fun i hi j hj => (meet _ hi).symm.trans (meet _ hj)

theorem weight_append (d : X → X → ℝ) (L R : List (X × X)) :
    weight d (L ++ R) = weight d L + weight d R := by simp [weight]

end Oct.Marked
