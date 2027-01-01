import MarkedTrim

/-!
Exact parametrization by an interval, recorded before taking an
intrinsic infimum. The concatenation lemma works even when the two
pieces share more than their marked endpoint.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {L R D : Complex V} {p : V → Plane}
  {a b z : V} {d e : ℝ}

structure Arc (D : Complex V) (p : V → Plane) (a b : V) (d : ℝ) (γ : ℝ → Point D) : Prop where
  pos : 0 < d
  first : (γ 0).val = dirac a
  last : (γ d).val = dirac b
  onto : ∀ x : Point D, ∃ t : ℝ, 0 ≤ t ∧ t ≤ d ∧ γ t = x
  path : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ d →
    ∃ l, Route (panel D) (develop D p) (γ s) (γ t) l (t-s)

def Along (D : Complex V) (p : V → Plane) (a b : V) (d : ℝ) : Prop :=
  ∃ γ, Arc D p a b d γ

theorem Along.concat (l : Along L p a b d) (r : Along R p b z e) :
    Along (L ∪ R) p a z (d+e) := by
  obtain ⟨α,h⟩ := l
  obtain ⟨β,k⟩ := r
  let U := fun t => includePoint (D:=L∪R) subset_union_left (α t)
  let W := fun t => includePoint (D:=L∪R) subset_union_right (β t)
  let γ := fun t => if t≤d then U t else W (t-d)
  have joint : U d = W 0 := Subtype.ext (h.last.trans k.first.symm)
  have left {t : ℝ} (ht : t≤d) : γ t = U t := ite_eq_left ht
  have right {t : ℝ} (ht : d≤t) : γ t = W (t-d) := by
    rcases ht.eq_or_lt with rfl|lt
    · rw [left le_rfl,sub_self,joint]
    · exact ite_eq_right (not_le.mpr lt)
  have lp {s t : ℝ} (hs : 0 ≤ s) (st : s≤t) (ht : t≤d) :
      ∃ i, Route (panel (L∪R)) (develop _ p) (U s) (U t) i (t-s) := by
    obtain ⟨_,u⟩ := h.path s t hs st ht
    exact Route.inclusion (f:=id) u subset_union_left
  have rp {s t : ℝ} (hs : d≤s) (st : s≤t) (ht : t≤d+e) :
      ∃ i, Route (panel (L∪R)) (develop _ p) (W (s-d)) (W (t-d)) i (t-s) := by
    obtain ⟨_,u⟩ := k.path (s-d) (t-d) (sub_nonneg.mpr hs) (by linarith)
      (by linarith)
    rw [sub_sub_sub_cancel_right] at u
    exact Route.inclusion (f:=id) u subset_union_right
  refine ⟨γ,add_pos h.pos k.pos,?_,?_,?_,?_⟩
  · rw [left h.pos.le];exact h.first
  · rw [right (le_add_of_nonneg_right k.pos.le),add_sub_cancel_left];exact k.last
  · intro x
    rcases realize_union.mp x.property with m|m
    · obtain ⟨t,ht,up,eq⟩ := h.onto ⟨x.val,m⟩
      refine ⟨t,ht,up.trans (le_add_of_nonneg_right k.pos.le),?_⟩
      rw [left up]
      exact Subtype.ext (congrArg (fun y : Point L => y.val) eq)
    · obtain ⟨t,ht,up,eq⟩ := k.onto ⟨x.val,m⟩
      refine ⟨d+t,add_nonneg h.pos.le ht,add_le_add le_rfl up,?_⟩
      rw [right (le_add_of_nonneg_right ht),add_sub_cancel_left]
      exact Subtype.ext (congrArg (fun y : Point R => y.val) eq)
  · intro s t hs st ht
    rcases le_total t d with u|u
    · rw [left (st.trans u),left u];exact lp hs st u
    rcases le_total d s with v|v
    · rw [right v,right u];exact rp v st ht
    rw [left v,right u]
    obtain ⟨_,f⟩ := lp hs v le_rfl
    obtain ⟨_,g⟩ := rp le_rfl u ht
    rw [sub_self,← joint] at g
    have path := f.append g
    rw [show d-s+(t-d)=t-s by ring] at path
    exact ⟨_,path⟩

end Oct.Marked
