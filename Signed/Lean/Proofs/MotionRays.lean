import MotionBetween
import MotionTile
import MotionEquilateral

/-! A wall develops injectively to a subset of one straight segment.
Two walls corresponding to different sides of a nondegenerate triangle
can have the same developed point only at the shared abstract label. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth Oct.MST
namespace Oct.Motion

theorem mix_area (a b c : XY) (t : ℝ) : area a b (mix t a c) = t * area a b c := by
  rw [area_mix_right]
  simp [area,det]

theorem mix_swap (a b : XY) (t : ℝ) : mix t a b = mix (1-t) b a := by
  unfold mix
  module

namespace Mesh
variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)}
  {a b c : V} {x y : T.Pt}

/-- The side data with orientation forgotten. -/
structure Ray (T : Mesh V) (p : V → XY) (a b : V) (Z : Set T.Pt) : Prop where
  first : T.atLabel a ∈ Z
  last : T.atLabel b ∈ Z
  inject : Set.InjOn (T.coords p) Z
  segment : ∀ x ∈ Z, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ T.coords p x = mix t (p a) (p b)

namespace Ray
variable {Z Y : Set T.Pt}

omit [Fintype V] in
theorem reverse (h : T.Ray p a b Z) : T.Ray p b a Z := by
  refine ⟨h.last,h.first,h.inject,?_⟩
  intro x hx
  obtain ⟨t,ht,hu,e⟩ := h.segment x hx
  exact ⟨1-t,by linarith,by linarith,e.trans (mix_swap _ _ _)⟩

omit [Fintype V] in
theorem hit (h : T.Ray p a b Z) (k : T.Ray p a c Y)
    (nz : area (p a) (p b) (p c) ≠ 0) (hx : x ∈ Z) (hy : y ∈ Y)
    (eq : T.coords p x = T.coords p y) : x = y := by
  obtain ⟨t,_,_,e⟩ := h.segment _ hx
  obtain ⟨s,_,_,d⟩ := k.segment _ hy
  have st := congrArg (area (p a) (p b)) (e.symm.trans (eq.trans d))
  rw [mix_area,mix_area,show area (p a) (p b) (p b) = 0 by simp [area,det,mul_comm],
    mul_zero] at st
  have u := (mul_eq_zero.mp st.symm).resolve_right nz
  have q : T.coords p y = T.coords p (T.atLabel a) := by simp [d,u,mix]
  exact (h.inject hx h.first (eq.trans q)).trans (k.inject hy k.first q).symm
end Ray

namespace Cycle.Wall
variable {o : T.Cycle} (w : o.Wall n p hp a b)

def Z := {x | w.zero x}

theorem ray : T.Ray p a b w.Z := by
  let s := T.surface n p hp
  have pos := s.pos (s.inj.ne w.distinct)
  have line := s.straight_of_clear (s.inj.ne w.distinct) (s.clear_if_active w.active)
  refine ⟨?_,?_,w.inj,?_⟩
  · exact (T.sweep_label w.w a).trans w.left
  · exact (T.sweep_label w.w b).trans w.right
  · intro x hx
    have k := w.trace.onLine _ (w.contained x hx)
    have coord := s.coordinate pos line k
    let t := s.d (s.label a) x / s.d (s.label a) (s.label b)
    have hi : t ≤ 1 := (div_le_one pos).mpr (by
      have u : s.On (s.label a) (s.label b) x := k
      unfold Surface.On at u
      linarith [s.nonneg x (s.label b)])
    refine ⟨t,div_nonneg (s.nonneg _ _) pos.le,hi,?_⟩
    change T.coords p x - T.coords p (T.atLabel a) =
      t • (T.coords p (T.atLabel b) - T.coords p (T.atLabel a)) at coord
    rw [T.at_coords,T.at_coords] at coord
    rw [sub_eq_iff_eq_add.mp coord]
    unfold mix
    module

include w in
theorem length : G n (p a - p b) = T.delta n p a b := Cycle.straight (T:=T) n p hp a b w.distinct w.active

include w in
theorem sign_positive {i : V} (h : 0 < w.w i) : o.inner a b i := by
  have ia : i ≠ a := fun e => h.ne' ((congrArg w.w e).trans w.left)
  have ib : i ≠ b := fun e => h.ne' ((congrArg w.w e).trans w.right)
  exact (o.vertex_partition ia ib).resolve_right (fun v => (w.neg i v).not_ge h.le)

include w in
theorem sign_negative {i : V} (h : w.w i < 0) : o.outer a b i := by
  have ia : i ≠ a := fun e => h.ne ((congrArg w.w e).trans w.left)
  have ib : i ≠ b := fun e => h.ne ((congrArg w.w e).trans w.right)
  exact (o.vertex_partition ia ib).resolve_left (fun v => h.not_ge (w.pos i v).le)

end Cycle.Wall
end Mesh
end Oct.Motion
