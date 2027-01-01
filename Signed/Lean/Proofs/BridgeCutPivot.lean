import BridgeSlots
import BridgeFixedEquality
/-! Find an outermost branching vertex in an arbitrary marked zero cluster. The path to the designated mark may turn through any of the three incident edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable [Fintype M] [Fintype J]

theorem Glued.interchange (g : Glued T τ u v) : Glued T τ v u := by
  refine ⟨g.same.symm,g.right,g.left,?_,List.perm_append_comm.trans g.marks⟩
  apply List.Perm.trans _ g.edges
  simp only [Limb.full,Limb.all,List.cons_append,g.same]
  exact List.Perm.cons _ List.perm_append_comm

theorem Glued.fork_in (g : Glued T τ u v) (at_node : joint j ∈ u.slots) :
    ∃ e u' v' w', Glued T τ (.fork e j u' v') w' := by
  induction u generalizing v with
  | tip e i =>
    cases i <;> simp [Limb.slots,joint,leaf] at at_node
  | fork e k l r left right =>
    simp only [Limb.slots,List.mem_cons,List.mem_append] at at_node
    rcases at_node with eq|a|b
    · have id : j=k := Sum.inr.inj (Option.some.inj eq)
      subst k
      exact ⟨_,_,_,_,g⟩
    · exact left g.shift_left a
    · exact right g.shift_right b

theorem rooted_at (T : Topology M J) (τ : Colour ≃ Colour) (j : J) (m : Option M) :
    ∃ e u v w, Glued T τ (.fork e j u v) w ∧ m ∈ w.marks := by
  obtain ⟨a,b,key,l,r,edges,marks,_⟩ := starting T τ
  have k : Glued T τ a b := ⟨key,l,r,edges,marks⟩
  obtain ⟨e,u,v,w,g⟩ : ∃ e u v w, Glued T τ (.fork e j u v) w := by
    rcases List.mem_append.mp (k.all_nodes (joint j)) with x|x
    · exact k.fork_in x
    · exact k.interchange.fork_in x
  have any_mark := g.marks.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ m))
  simp only [List.mem_append,Limb.marks] at any_mark
  rcases any_mark with (a|a)|a
  · exact ⟨_,_,_,_,g.shift_left.interchange,a⟩
  · exact ⟨_,_,_,_,g.shift_right.interchange,a⟩
  · exact ⟨_,_,_,_,g,a⟩

theorem Glued.no_repeat (g : Glued T τ u w) : (u.marks ++ w.marks).Nodup :=
  g.marks.nodup_iff.mpr (Finset.nodup_toList _)

theorem Glued.exclusive (g : Glued T τ u w) (in_w : m ∈ w.marks) : m ∉ u.marks :=
  fun first => (List.nodup_append.mp g.no_repeat).2.2 _ first _ in_w rfl

structure Pivot (T : Topology M J) (τ : Colour ≃ Colour) (hit : Node M J → Prop)
    (m : Option M) (e : M ⊕ J) (j : J) (u v w : Limb M J) : Prop where
  glued : Glued T τ (.fork e j u v) w
  outside : m ∈ w.marks
  centre : hit (joint j)
  left : ¬ hit u.root
  right : ¬ hit v.root

theorem Glued.descend {hit : Node M J → Prop}
    (only : ∀ i, hit (leaf i) → i = m)
    (g : Glued T τ u w) (out : m ∈ w.marks) (here : hit u.root) :
    ∃ e j u' v' w', Pivot T τ hit m e j u' v' w' := by
  induction u generalizing w with
  | tip e i =>
    have q := only i here
    exact (g.exclusive out (by simp [Limb.marks,q])).elim
  | fork e j l r left right =>
    by_cases a : hit l.root
    · exact left g.shift_left (List.mem_append_right _ out) a
    by_cases b : hit r.root
    · exact right g.shift_right (List.mem_append_left _ out) b
    exact ⟨e,j,l,r,w,g,out,here,a,b⟩

theorem outermost (T : Topology M J) (τ : Colour ≃ Colour) {hit : Node M J → Prop}
    (only : ∀ i, hit (leaf i) → i = m) (touch : hit (joint j)) :
    ∃ e j u v w, Pivot T τ hit m e j u v w := by
  obtain ⟨e,u,v,w,k,l⟩ := rooted_at T τ j m
  exact k.descend only l touch

end Oct.Bridge.Rooted
