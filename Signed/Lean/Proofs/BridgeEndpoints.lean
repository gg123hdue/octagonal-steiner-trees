import BridgeCorner
import BridgeSplice
import BridgeSlots
/-! Paths from the missing edge to the first leaf and from the last leaf to that edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f g : M ⊕ J} {j : J} {x y z : Node M J} {a b : Option M}
  {u v w : Limb M J} {m n : ℕ} {l : List (Node M J)}

variable (P : Pose T) (O : V) (name : Option M → Disk.Idx)

theorem Track.inpath (h : Track T P.ink x u) :
    ∃ a r f l, u.marks = a::r ∧
      Road T (Corners T (P.physical O)) x u.key f (leaf a) (P.draw name u).enter l ∧
      (l++[leaf a]).Sublist u.slots := by
  induction h with
  | @tip e i z link => exact ⟨i,[],e,[],rfl,.one link.rev,.refl _⟩
  | @fork e j v w y link cyc left right il ir =>
    obtain ⟨a,r,f,l,first,path,sub⟩ := il
    refine ⟨a,r++w.marks,f,joint j::l,?_,?_,?_⟩
    · rw [Limb.marks,first,List.cons_append]
    · rw [Pose.draw,Tree.enter,Nat.add_comm]
      exact .cons link.rev (P.physical_bend O j cyc.1) path
    · exact (sub.trans (List.sublist_append_left _ _)).cons_cons _

theorem Track.outpath (h : Track T P.ink x u) :
    ∃ a r f l, u.marks = r++[a] ∧
      Road T (Corners T (P.physical O)) (leaf a) f u.key x (P.draw name u).leave l ∧
      (leaf a::l).reverse.Sublist u.slots := by
  induction h with
  | @tip e i z link => exact ⟨i,[],e,[],rfl,.one link,by simp [Limb.slots]⟩
  | @fork e j v w y link cyc left right il ir =>
    obtain ⟨a,r,f,l,last,path,sub⟩ := ir
    refine ⟨a,v.marks++r,f,l++[joint j],?_,?_,?_⟩
    · rw [Limb.marks,last,List.append_assoc]
    · rw [Pose.draw,Tree.leave]
      have t : Tree.turnR (P.tag e) = tick (P.tag w.key) := by
        have hw : P.tag w.key = (P.tag e+2)%3 := cyc.2
        have he := P.valid e
        unfold Tree.turnR tick
        split_ifs <;> omega
      rw [t]
      exact path.snoc (P.physical_bend O j cyc.rotate.rotate.1) link
    · rw [← List.cons_append,List.reverse_append,List.reverse_singleton,List.singleton_append]
      exact (sub.trans (List.sublist_append_right _ _)).cons_cons _

end Oct.Bridge.Rooted
