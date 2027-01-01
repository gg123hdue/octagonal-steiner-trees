import MotionRoom
import MotionBlock

/-! Interiors of distinct chambers are disjoint. A nonlabel point on a
common boundary determines both endpoints of the common edge. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Mesh.Room
variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {a b : V} {x : T.Pt} (R S : Room o U) (A : Atlas o n p hp U)

theorem wall_vertices (hx : x ∈ R.body A) (free : ∀ i, x ≠ T.atLabel i)
    (w : o.Wall n p hp a b) (hxw : w.zero x) :
    a ∈ R.face.val ∧ b ∈ R.face.val := by
  let g := R.sector A
  have mem (i : V) (e : i=a ∨ i=b) : i ∈ R.face.val := by
    apply (R.label A i).mp
    change 0 ≤ T.sweep g.base.w (T.atLabel i) ∧ T.sweep g.left.w (T.atLabel i) ≤ 0 ∧
      T.sweep g.right.w (T.atLabel i) ≤ 0
    simp only [sweep_label]
    have q := w.contained _ hxw
    exact ⟨le_of_not_gt fun h => hx.1.not_gt
        (g.base.negative_at w (A.eqLen g.base w) e h q (free _) (free _)),
      le_of_not_gt fun h => hx.2.1.not_gt
        (g.left.positive_at w (A.eqLen g.left w) e h q (free _) (free _)),
      le_of_not_gt fun h => hx.2.2.not_gt
        (g.right.positive_at w (A.eqLen g.right w) e h q (free _) (free _))⟩
  exact ⟨mem a (Or.inl rfl),mem b (Or.inr rfl)⟩

theorem wall_in_body (lt : o.r a < o.r b) (e : U.shares a b)
    (ha : a ∈ R.face.val) (hb : b ∈ R.face.val) (hx : (A.wall lt e).zero x) :
    x ∈ R.body A := by
  by_cases u : x = T.atLabel a
  · exact u.symm ▸ (R.label A a).mpr ha
  by_cases v : x = T.atLabel b
  · exact v.symm ▸ (R.label A b).mpr hb
  let g := R.sector A
  let w := A.wall lt e
  have q := w.contained _ hx
  have m := g.base.pos _ ⟨R.ab,R.bc⟩
  have l := g.left.neg _ (Or.inr R.bc)
  have r := g.right.neg _ (Or.inl R.ab)
  rcases R.sorted lt ha hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(g.base.positive_at w (A.eqLen g.base w) (Or.inr rfl) m q u v).le, (show T.sweep w.w x = 0 from hx).le,
      (g.right.negative_at w (A.eqLen g.right w) (Or.inl rfl) r q u v).le⟩
  · exact ⟨(show T.sweep w.w x = 0 from hx).ge,(g.left.negative_at w (A.eqLen g.left w) (Or.inr rfl) l q u v).le,
      (g.right.negative_at w (A.eqLen g.right w) (Or.inl rfl) r q u v).le⟩
  · exact ⟨(g.base.positive_at w (A.eqLen g.base w) (Or.inl rfl) m q u v).le,
      (g.left.negative_at w (A.eqLen g.left w) (Or.inr rfl) l q u v).le,(show T.sweep w.w x = 0 from hx).le⟩

theorem nonzero {x : T.Pt} (hx : x ∈ R.body A) (out : x ∉ R.border A)
    (lt : o.r a < o.r b) (e : U.shares a b) : T.sweep (A.wall lt e).w x ≠ 0 := by
  intro h
  have free := ((R.sector A).interior A.exactSides hx out).1
  obtain ⟨u,v⟩ := R.wall_vertices A hx free (A.wall lt e) h
  exact out (R.border_of_wall A lt e u v h)

theorem contains (hx : x ∈ R.body A) (out : x ∉ R.border A) (hy : x ∈ S.body A) :
    R.body A ⊆ S.body A := by
  let g := S.sector A
  have k := (R.sector A).region A.exactSides
  have u : ∀ z ∈ R.body A, z ∉ R.border A → T.sweep g.base.w z ≠ 0 :=
    fun _ a b => R.nonzero A a b S.ac (A.shares g.base)
  have v : ∀ z ∈ R.body A, z ∉ R.border A → -T.sweep g.left.w z ≠ 0 :=
    fun _ a b => neg_ne_zero.mpr (R.nonzero A a b S.ab (A.shares g.left))
  have w : ∀ z ∈ R.body A, z ∉ R.border A → -T.sweep g.right.w z ≠ 0 :=
    fun _ a b => neg_ne_zero.mpr (R.nonzero A a b S.bc (A.shares g.right))
  intro z hz
  exact ⟨k.constant_sign _ (T.sweep_cont _) u hx out hy.1 z hz,
    neg_nonneg.mp (k.constant_sign _ (T.sweep_cont _).neg v hx out (neg_nonneg.mpr hy.2.1) z hz),
    neg_nonneg.mp (k.constant_sign _ (T.sweep_cont _).neg w hx out (neg_nonneg.mpr hy.2.2) z hz)⟩

theorem overlap (hx : x ∈ R.body A) (hy : x ∈ S.body A) (ne : R ≠ S) : x ∈ R.border A := by
  by_contra bad
  have sub : R.face.val ⊆ S.face.val :=
    fun i hi => (S.label A i).mp (R.contains S A hx bad hy ((R.label A i).mpr hi))
  have eq := Finset.eq_of_subset_of_card_le sub
    (by rw [U.polygon.card _ R.face.property,U.polygon.card _ S.face.property])
  exact ne (face_inj (Subtype.ext eq))

end Oct.Motion.Mesh.Room
