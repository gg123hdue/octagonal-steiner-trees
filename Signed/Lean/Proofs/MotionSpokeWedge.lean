import MotionSpokeCrossing

/-! Whenever two endpoints are joined by a chain in an open
supporting half-plane, a transverse smooth geodesic cannot return
to the apex at any intermediate scale. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.Lattice
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] {T : Mesh V}
    {p : V → XY} {u v w : T.Pt}

theorem oct_direct (line : Sight T p u v) :
    T.oct p u v = N (T.coords p u - T.coords p v) := by
  have upper := Direct.oct (T:=T) (p:=p) (x:=u) (y:=v) (Eq.symm line)
  rw [N_sub_comm] at upper
  exact le_antisymm upper (T.polygon.joined _ _ _).chord

theorem oct_on (hp : Positive T.faces (Mesh.placement p))
    (line : Sight T p u v) (visit : T.between 0 p u v w) :
    T.oct p u w + T.oct p w v = T.oct p u v := by
  let S := T.surface 0 p hp
  obtain ⟨l,r⟩ := S.substraight (Eq.symm line) visit
  have tight : G 0 ((T.coords p u - T.coords p w) + (T.coords p w - T.coords p v)) =
      G 0 (T.coords p u - T.coords p w) + G 0 (T.coords p w - T.coords p v) := by
    rw [sub_add_sub_cancel,← line,show G 0 (T.coords p u - T.coords p w) = _ from l,
      show G 0 (T.coords p w - T.coords p v) = _ from r]
    exact Eq.symm visit
  have h := Oct.Bridge.Rooted.carry_equality tight N N_zero N_smul
  rw [sub_add_sub_cancel] at h
  rw [oct_direct line,oct_direct (u:=u) (v:=w) (Eq.symm l),oct_direct (u:=w) (v:=v) (Eq.symm r)]
  exact h.symm

variable [Fintype V] {z x y : V} {H : Form} {a b : ℝ → T.Pt}

theorem transverse (hp : Positive T.faces (Mesh.placement p))
    (left : Sight T p (T.atLabel z) (T.atLabel x))
    (right : Sight T p (T.atLabel z) (T.atLabel y))
    (hx : 0 < H (p x - p z)) (hy : 0 < H (p y - p z))
    (path : Above T p z H (T.atLabel x) (T.atLabel y))
    (u : Chord (T.surface 0 p hp) (T.atLabel z) (T.atLabel x) a)
    (v : Chord (T.surface 0 p hp) (T.atLabel z) (T.atLabel y) b) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, Sight T p (a t) (b t) ∧
      ∃ i, T.between 0 p (a t) (b t) (T.atLabel i) := by
  let S := T.surface 0 p hp
  apply first_crossing hp u v
  intro t ht
  have w : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have nx : T.atLabel z ≠ a t := fun e => (u.inner ht).1.ne' ((S.zero _ _).mpr e)
  have ny : T.atLabel z ≠ b t := fun e => (v.inner ht).1.ne' ((S.zero _ _).mpr e)
  obtain ⟨back,fwd⟩ := S.substraight (Eq.symm right) (v.along t w)
  have last : 0 ≤ H (vec p z (b t)) := by
    obtain ⟨r,hr,e⟩ := along hp (v.along t w) ny.symm (Eq.symm right)
    rw [e,vec_label,map_smul,smul_eq_mul]
    exact mul_nonneg hr.le hy.le
  have extended : Above T p z H (T.atLabel x) (b t) :=
    Relation.ReflTransGen.tail path
      ⟨Eq.symm (S.rev fwd),by rw [vec_label]; exact hy,last⟩
  exact avoid hp ny (by rw [vec_label]; exact hx) extended left (Eq.symm back)
    (u.along t w) nx

end Oct.Motion.Spoke
