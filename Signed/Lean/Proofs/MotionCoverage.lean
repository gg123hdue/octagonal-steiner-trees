import MotionRoom

/-! Coverage of the old disk by the new triangular sectors. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST
namespace Oct.Motion.Mesh.Atlas
variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  (A : Atlas o n p hp U) (r : V) {a b : ℕ}

include A in
theorem entry (e : (a,b) ∈ (o.survey r n p hp).arcs) :
    o.r (o.order r a) < o.r (o.order r b) ∧ U.shares (o.order r a) (o.order r b) := by
  obtain ⟨lt,hi,act⟩ := (o.survey r n p hp).member.mp e
  have ord : o.r (o.order r a) < o.r (o.order r b) := by
    rw [o.order_eq r (lt.trans hi),o.order_eq r hi]
    exact lt
  have ne := fun e => ord.ne (congrArg o.r e)
  exact ⟨ord,(A.edges _ _ ne).mpr (act.symm.trans (A.common _ _ ne))⟩

def cut (e : (a,b) ∈ (o.survey r n p hp).arcs) :=
  A.wall (A.entry r e).1 (A.entry r e).2

theorem descend (h : Fills (o.survey r n p hp).arcs a b) (x : T.Pt)
    (inside : 0 ≤ T.sweep (A.cut r h.root).w x)
    (terminal : a + 1 = b → 0 < T.sweep (A.cut r h.root).w x) :
    ∃ R : Room o U, x ∈ R.body A := by
  induction h with
  | @side a e =>
    obtain ⟨i,_,pos⟩ := pos_label (terminal rfl)
    obtain ⟨u,v⟩ := (A.cut r e).sign_positive pos
    obtain ⟨lt,hi,_⟩ := (o.survey r n p hp).member.mp e
    rw [o.order_eq r (lt.trans hi)] at u
    rw [o.order_eq r hi] at v
    omega
  | @split a c b e ac cb l k hl hk =>
    by_cases u : 0 < T.sweep (A.cut r l.root).w x
    · exact hl u.le (fun _ => u)
    by_cases v : 0 < T.sweep (A.cut r k.root).w x
    · exact hk v.le (fun _ => v)
    obtain ⟨left,le⟩ := A.entry r l.root
    obtain ⟨right,re⟩ := A.entry r k.root
    obtain ⟨base,be⟩ := A.entry r e
    have m := Number.clique U.polygon (fun t => left.ne (congrArg o.r t))
      (fun t => base.ne (congrArg o.r t)) (fun t => right.ne (congrArg o.r t))
      (edge_iff.mpr le) (edge_iff.mpr be) (edge_iff.mpr re)
    let R : Room o U := ⟨_,_,_,left,right,m⟩
    exact ⟨R,inside,not_lt.mp u,not_lt.mp v⟩

theorem cover (fill : Fills (o.survey r n p hp).arcs 0 (Fintype.card V - 1)) (x : T.Pt) :
    ∃ R : Room o U, x ∈ R.body A := by
  have many : 3 ≤ Fintype.card V := by
    obtain ⟨q⟩ := Number.order_exists T.polygon
    have h := q.many
    rwa [Finset.eq_univ_of_forall T.full,Finset.card_univ] at h
  apply A.descend r fill x
  · by_contra! bad
    obtain ⟨i,_,neg⟩ := neg_label bad
    have h := (A.cut r fill.root).sign_negative neg
    unfold Cycle.outer at h
    rw [o.order_eq r (by omega : 0 < Fintype.card V),
      o.order_eq r (by omega : Fintype.card V - 1 < Fintype.card V)] at h
    have := o.bound i
    omega
  · intro h
    omega

end Oct.Motion.Mesh.Atlas
