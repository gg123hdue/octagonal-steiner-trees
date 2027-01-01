import BridgeRoute
/-! Selecting the cherry before resolving the orientation of the lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {M J : Type} {T : Topology M J} {a b : Limb M J}
variable {t : ℝ} {x : Node M J}

def Limb.reverse : Limb M J → Limb M J
  | .tip e i => .tip e i
  | .fork e j l v => .fork e j v.reverse l.reverse

theorem Limb.back_root (a : Limb M J) : a.reverse.root=a.root := by cases a <;> rfl
theorem Limb.back_key (a : Limb M J) : a.reverse.key=a.key := by cases a <;> rfl
theorem Limb.back_marks (a : Limb M J) : a.reverse.marks=a.marks.reverse := by
  induction a with
  | tip => rfl
  | fork _ _ _ _ l v => rw [reverse,marks,l,v,marks,List.reverse_append]

theorem Limb.back_edges (a : Limb M J) : a.reverse.edges.Perm a.edges := by
  induction a with
  | tip => exact List.Perm.refl _
  | fork e j l v il iv =>
    rw [reverse,edges,edges,back_key,back_key]
    have m := (iv.append il).trans List.perm_append_comm
    exact (List.Perm.swap _ _ _).trans ((m.cons _).cons _)

theorem reverse_paint (T : Topology M J) (t : ℝ) (e : M ⊕ J) :
    paint T (palette t true) e = 2-paint T (palette t false) e := rfl

theorem Cyclic.reflected {e l v : M ⊕ J} (p : Cyclic T (palette t false) e l v) :
    Cyclic T (palette t true) e v l := by
  have hi : paint T (palette t false) e<3 := (palette t false _).isLt
  unfold Cyclic at *
  rw [reverse_paint,reverse_paint,reverse_paint]
  omega

theorem Track.reversed (h : Track T (palette t false) x a) :
    Track T (palette t true) x a.reverse := by
  induction h with
  | tip l => exact .tip l
  | fork l c _ _ ih ig =>
    apply Track.fork l _ ig ih
    rw [Limb.back_key,Limb.back_key]
    exact c.reflected

variable [Fintype M] [Fintype J]

theorem Glued.reversed (h : Glued T (palette t false) a b) :
    Glued T (palette t true) a.reverse b.reverse := by
  refine ⟨by rw [Limb.back_key,Limb.back_key,h.same],?_,?_,?_,?_⟩
  · rw [Limb.back_root]
    exact h.left.reversed
  · rw [Limb.back_root]
    exact h.right.reversed
  · apply List.Perm.trans _ h.edges
    rw [Limb.full,Limb.all,Limb.back_key,Limb.full,Limb.all]
    exact (a.back_edges.cons _).append b.back_edges
  · rw [Limb.back_marks,Limb.back_marks]
    exact ((List.reverse_perm _).append (List.reverse_perm _)).trans h.marks

theorem Glued.orient (h : Glued T (palette t false) a b) (mirror : Bool) :
    ∃ x y, Glued T (palette t mirror) x y ∧ x.root=a.root ∧
      x.marks.length=a.marks.length := by
  cases mirror with
  | false => exact ⟨a,b,h,rfl,rfl⟩
  | true => exact ⟨_,_,h.reversed,a.back_root,by rw [Limb.back_marks,List.length_reverse]⟩

end Oct.Bridge.Rooted
