import MotionSpokeFinite
import MotionSpokePath

/-! An octagonal active contact is a single strictly-convex chord.
A smooth minimizing route, with any prescribed intermediate label,
has an octagonally calibrated first leg. Thus no intermediate label
can occur, including a free label absent from the terminal set. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {a b z : V}

theorem first_exact (hp : Positive T.faces (Mesh.placement p)) (az : a ≠ z) (zb : z ≠ b)
    (jump : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z))
    (line : Direct p (T.atLabel a) (T.atLabel z)) :
    Tilt.base T p a b = Tilt.base T p a z + Tilt.base T p z b := by
  obtain ⟨_,σ,hσ,W,_,tail⟩ := finite_calibrate hp zb _ le_rfl
  obtain ⟨π,_,cert⟩ := finite_extend hp az jump line tail hσ
  exact le_antisymm (T.oct_triangle p _ _ _)
    ((add_le_add (line.bound cert.norm) tail.value).trans_eq cert.supports.1)

theorem active_clear (hp : Positive T.faces (Mesh.placement p))
    (active : bottle (Tilt.base T p) a b = Tilt.base T p a b) :
    (T.surface 0 p hp).Clear (T.atLabel a) (T.atLabel b) := by
  let S := T.surface 0 p hp
  intro i hi
  change T.atLabel i = T.atLabel a ∨ T.atLabel i = T.atLabel b
  by_contra! interior
  obtain ⟨z,az,first,line⟩ := first_leg hp (fun eq : a = i => interior.1 (congrArg T.atLabel eq.symm))
  obtain ⟨mid,total⟩ := S.on_extend (S.reverse_on hi) (S.reverse_on first)
  have zb : z ≠ b := by
    intro eq
    subst z
    unfold Surface.On at mid
    rw [S.diag] at mid
    exact (add_pos (S.pos interior.2.symm) (S.pos interior.2)).ne' mid
  have nonneg (x y : V) : 0 ≤ Tilt.base T p x y :=
    (T.polygon.joined (Mesh.placement p) _ _).nonneg
  have pos (x y : V) (ne : x ≠ y) : 0 < Tilt.base T p x y :=
    lt_of_le_of_ne (nonneg _ _) fun e => ne (T.at_inj ((T.polygon.dist_zero hp _ _).mp e.symm))
  exact no_third_label (bottle_tri _) (fun i j => bottle_edge (nonneg i j))
    active (pos _ _ az) (pos _ _ zb) (first_exact hp az zb (S.reverse_on total) line)

theorem active_sight (hp : Positive T.faces (Mesh.placement p))
    (active : bottle (Tilt.base T p) a b = Tilt.base T p a b) :
    Sight T p (T.atLabel a) (T.atLabel b) := by
  by_cases e : a = b
  · subst b
    rw [Sight,sub_self,G_zero]
    exact (T.rho_zero _ _ hp _ _).mpr rfl
  exact Eq.symm ((T.surface 0 p hp).straight_of_clear (T.at_inj.ne e) (active_clear hp active))

end Oct.Motion.Spoke
