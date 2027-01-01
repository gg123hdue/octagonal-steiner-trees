import BridgeFlow
/-! Reroot an intrinsic tree at a cherry. All incidences, order and multiplicities are transported. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
variable [Fintype M] [Fintype J]

structure Glued (T : Topology M J) (τ : Colour ≃ Colour) (x y : Limb M J) : Prop where
  same : x.key=y.key
  left : Track T τ y.root x
  right : Track T τ x.root y
  edges : (x.full y).Perm Finset.univ.toList
  marks : (x.marks++y.marks).Perm Finset.univ.toList

variable {e : M ⊕ J} {j : J} {x y l v : Limb M J}

theorem Glued.shift_left (h : Glued T τ (.fork e j l v) y) :
    Glued T τ l (.fork l.key j v y) := by
  classical
  have eq : y.key=e := h.same.symm
  have hx : Track T τ (joint j) y := h.right
  have marks := h.marks
  have edges := h.edges
  cases h.left with
  | fork link ccw a b =>
    refine ⟨rfl,a,.fork a.link.rev (by rw [eq];exact ccw.rotate) b hx,?_,?_⟩
    · apply List.Perm.trans _ edges
      apply List.perm_iff_count.mpr
      intro z
      simp only [Limb.full,Limb.edges,Limb.all,eq,List.count_append,List.count_cons]
      rw [Limb.key]
      omega
    · simp only [Limb.marks,List.append_assoc] at marks ⊢
      exact marks

theorem Glued.shift_right (h : Glued T τ (.fork e j l v) y) :
    Glued T τ v (.fork v.key j y l) := by
  classical
  have eq : y.key=e := h.same.symm
  have hx : Track T τ (joint j) y := h.right
  have marks := h.marks
  have edges := h.edges
  cases h.left with
  | fork link ccw a b =>
    refine ⟨rfl,b,.fork b.link.rev (by rw [eq];exact ccw.rotate.rotate) hx a,?_,?_⟩
    · apply List.Perm.trans _ edges
      apply List.perm_iff_count.mpr
      intro z
      simp only [Limb.full,Limb.edges,Limb.all,eq,List.count_append,List.count_cons]
      rw [Limb.key]
      omega
    · apply List.Perm.trans _ marks
      apply List.perm_iff_count.mpr
      intro z
      simp only [Limb.marks,List.count_append]
      omega

theorem Glued.cherry (h : Glued T τ x y) (many : 2 ≤ x.marks.length) :
    ∃ a b : Limb M J, Glued T τ a b ∧ a.marks.length=2 := by
  induction x generalizing y with
  | tip e i => simp [Limb.marks] at many
  | fork e j l v il ir =>
    by_cases hl : 2 ≤ l.marks.length
    · exact il h.shift_left hl
    by_cases hv : 2 ≤ v.marks.length
    · exact ir h.shift_right hv
    refine ⟨_,_,h,?_⟩
    rw [Limb.marks,List.length_append] at many ⊢
    omega

theorem Glued.card (h : Glued T τ x y) :
    x.marks.length+y.marks.length=Fintype.card M+1 := by
  simpa using h.marks.length_eq

theorem at_cherry (T : Topology M J) (τ : Colour ≃ Colour) (many : 3 ≤ Fintype.card M) :
    ∃ x y : Limb M J, Glued T τ x y ∧ x.marks.length=2 ∧ 2 ≤ y.marks.length := by
  classical
  obtain ⟨a,b,key,l,v,edges,marks,n⟩ := starting T τ
  have h : Glued T τ a b := ⟨key,l,v,edges,marks⟩
  obtain ⟨x,y,q,r⟩ := h.cherry (by omega)
  have c := q.card
  exact ⟨x,y,q,r,by omega⟩

end Oct.Bridge.Rooted
