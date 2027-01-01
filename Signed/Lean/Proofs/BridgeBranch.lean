import BridgeSlots
/-! A tripod through any three selected leaves admits internally disjoint directed paths. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f g : M ⊕ J} {j : J} {x y z : Node M J} {a b : Option M}
  {u v w : Limb M J} {m n : ℕ} {l : List (Node M J)}

abbrev anyTurn (M J : Type) : Rule M J := fun _ _ _ _ => True

def Branch (T : Topology M J) (x : Node M J) (e : M ⊕ J) (a : Option M)
    (l : List (Node M J)) :=
  ∃ f, Road T (anyTurn M J) x e f (leaf a) 0 l

theorem Track.way (h : Track T τ x u) (ha : a ∈ u.marks) :
    ∃ l, Branch T x u.key a l ∧ (l++[leaf a]).Sublist u.slots := by
  induction h with
  | @tip e i z link =>
    have eq : a = i := List.mem_singleton.mp ha
    subst i
    exact ⟨[],⟨_,.one link.rev⟩,List.Sublist.refl _⟩
  | @fork e j r s z link _ _ _ il ir =>
    rcases List.mem_append.mp ha with hit|hit
    · obtain ⟨l,⟨f,route⟩,sub⟩ := il hit
      refine ⟨joint j::l,⟨f,Road.cons (m:=0) link.rev trivial route⟩,?_⟩
      exact (sub.trans (List.sublist_append_left _ _)).cons_cons _
    · obtain ⟨l,⟨f,route⟩,sub⟩ := ir hit
      refine ⟨joint j::l,⟨f,Road.cons (m:=0) link.rev trivial route⟩,?_⟩
      exact (sub.trans (List.sublist_append_right _ _)).cons_cons _

variable [Fintype M] [Fintype J] {c : Option M}

/-- The single no-repetition assertion includes pairwise disjointness
of the three paths after their common initial junction is deleted. -/
theorem Glued.trident (q : Glued T τ (.fork e j u v) w)
    (ha : a ∈ w.marks) (hb : b ∈ u.marks) (hc : c ∈ v.marks) :
    ∃ la lb lc, Branch T (joint j) e a la ∧ Branch T (joint j) u.key b lb ∧
      Branch T (joint j) v.key c lc ∧
      (joint j :: (((lb ++ [leaf b]) ++ (lc ++ [leaf c])) ++ (la ++ [leaf a]))).Nodup := by
  obtain ⟨la,p,sa⟩ := q.right.way ha
  have key : w.key=e := q.same.symm
  rw [key] at p
  obtain ⟨lb,r,sb⟩ := q.shift_left.left.way hb
  obtain ⟨lc,s,sc⟩ := q.shift_right.left.way hc
  refine ⟨la,lb,lc,p,r,s,?_⟩
  exact q.unique.sublist (((sb.append sc).append sa).cons_cons _)

end Oct.Bridge.Rooted
