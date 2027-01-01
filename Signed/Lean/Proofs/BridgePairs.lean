import BridgeEndpoints
import OctLatticeTurns
/-! Every entry in the ledger is realized by a simple path with its actual angles. -/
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

private theorem with_joint {α : Type} {a : α} {r s l v : List α}
    (nodes : (a::(r++s)).Nodup) (first : l.reverse.Sublist r) (last : v.Sublist s) :
    (l++a::v).Nodup := by
  have lhs := nodes.sublist ((first.append last).cons_cons a)
  have right := ((List.reverse_perm l).append_right v).cons a
  exact List.perm_middle.nodup_iff.mpr (right.nodup lhs)

private theorem with_edge {α : Type} {r s l v : List α}
    (nodes : (r++s).Nodup) (first : l.reverse.Sublist r) (last : v.Sublist s) :
    (l++v).Nodup :=
  ((List.reverse_perm l).append_right v).nodup (nodes.sublist (first.append last))

theorem Track.pairs (h : Track T P.ink x u) (uniq : u.slots.Nodup) :
    Pairs T (Corners T (P.physical O)) u.marks (P.draw name u).turns := by
  induction h with
  | tip => exact .one _
  | @fork e j v w y link cyc left right il ir =>
    obtain ⟨a,s,f,l,last,out,subL⟩ := left.outpath P O name
    obtain ⟨b,d,g,r,first,back,subR⟩ := right.inpath P O name
    have nodes : (joint j::(v.slots++w.slots)).Nodup := uniq
    obtain ⟨nl,nr,_⟩ := List.nodup_append.mp (List.nodup_cons.mp nodes).2

    have inL := il nl
    have inR := ir nr
    rw [first] at inR
    rw [Pose.draw,Tree.turns,Limb.marks,first]
    apply inL.splice inR last
    have mid : Tree.turnM (P.tag e)=tick (P.tag v.key) := by
      have hv : P.tag v.key=(P.tag e+1)%3 := cyc.1
      have he := P.valid e
      unfold Tree.turnM tick
      split_ifs <;> omega
    rw [mid]
    refine ⟨f,g,l++joint j::r,?_,?_⟩
    · exact out.join_aux rfl (P.physical_bend O j cyc.rotate.1) back
    · simpa only [List.cons_append,List.append_assoc] using with_joint nodes subL subR

variable [Fintype M] [Fintype J]

theorem Glued.pairs (h : Glued T P.ink u v) :
    Pairs T (Corners T (P.physical O)) (u.marks++v.marks)
      (ledger (P.draw name u) (P.draw name v)) := by
  obtain ⟨a,s,f,l,last,out,subL⟩ := h.left.outpath P O name
  obtain ⟨b,d,g,r,first,back,subR⟩ := h.right.inpath P O name
  obtain ⟨nl,nr,_⟩ := List.nodup_append.mp h.unique
  have inL := h.left.pairs P O name nl
  have inR := h.right.pairs P O name nr
  rw [first] at inR ⊢
  apply inL.splice inR last
  rw [← h.same] at back
  refine ⟨f,g,l++r,?_,?_⟩
  · exact out.merge h.left.link back
  · simpa only [List.cons_append,List.append_assoc] using with_edge h.unique subL subR

end Oct.Bridge.Rooted
