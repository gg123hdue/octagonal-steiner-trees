import MotionSpokeHidden

/-! A shortest route starting on one side of a strict separator
cannot return to that separator on the same branch. No uniqueness
of arbitrary shortest routes is used. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] {T : Mesh V} {z h : V} {X Y R : T.Pt}
    {p : V → XY} {H : Form}

def Direct (p : V → XY) (X Y : T.Pt) :=
  G 0 (T.coords p X - T.coords p Y) = T.rho 0 p X Y

theorem along (hp : Positive T.faces (Mesh.placement p))
    (on_ray : T.between 0 p (T.atLabel z) Y X)
    (nz : X ≠ T.atLabel z) (dir : Direct p (T.atLabel z) Y) :
    ∃ t : ℝ, 0 < t ∧ vec p z X = t • vec p z Y := by
  let S := T.surface 0 p hp
  have pos : 0 < S.d (T.atLabel z) X := S.pos nz.symm
  have up : 0 < S.d (T.atLabel z) Y := by
    have e : S.On (T.atLabel z) Y X := on_ray
    unfold Surface.On at e
    exact (add_pos_of_pos_of_nonneg pos (S.nonneg X Y)).trans_eq e
  have eq := S.coordinate up dir on_ray
  change T.coords p X - T.coords p (T.atLabel z) =
    _ • (T.coords p Y - T.coords p (T.atLabel z)) at eq
  rw [T.at_coords] at eq
  exact ⟨_,div_pos pos up,eq⟩

theorem no_return [Fintype V] (hp : Positive T.faces (Mesh.placement p))
    (edge : T.shares z h) (side : H (p h - p z) < 0) (hx : 0 ≤ H (vec p z X))
    (nz : X ≠ T.atLabel z)
    (ray : T.between 0 p (T.atLabel z) Y X) (next : T.between 0 p X Y R)
    (s : T.supported R z h) : False := by
  let S := T.surface 0 p hp
  obtain ⟨f,hz,hh⟩ := edge
  have line : Direct p (T.atLabel z) R :=
    (T.on_panel 0 p (show T.atLabel z ∈ panel T.faces f from dirac_mem hz)
      (Mesh.supported_panel s hz hh)).symm
  obtain ⟨t,ht,eq⟩ := along hp (S.on_extend ray next).1 nz line
  have ne : R ≠ T.atLabel z := by
    intro e
    have b : S.On (T.atLabel z) R X := (S.on_extend ray next).1
    unfold Surface.On at b
    rw [e,S.diag] at b
    exact (add_pos (S.pos nz.symm) (S.pos nz)).ne' b
  rw [eq,map_smul,smul_eq_mul] at hx
  exact hx.not_gt (mul_neg_of_pos_of_neg ht (supported_negative side s ne))

namespace Order

variable [Fintype V] (o : Order T z)

theorem stay_left (hp : Positive T.faces (Mesh.placement p))
    (edge : T.shares z h) (side : H (p h - p z) < 0) (hx : 0 ≤ H (vec p z X))
    (nz : X ≠ T.atLabel z) (pos : 0 < T.sweep (o.cut h) X)
    (ray : T.between 0 p (T.atLabel z) Y X) : 0 < T.sweep (o.cut h) Y := by
  rcases lt_trichotomy 0 (T.sweep (o.cut h) Y) with a|a|a
  · exact a
  · have near : T.between 0 p X Y Y := by
      unfold Mesh.between
      rw [(T.rho_zero 0 p hp Y Y).mpr rfl,add_zero]
    exact (no_return hp edge side hx nz ray near (o.cut_zero edge a.symm)).elim
  · obtain ⟨_,_,q⟩ := T.rho_attains 0 p X Y
    obtain ⟨R,hR,v⟩ := T.sweep_route 0 p (o.cut h) q rfl pos a
    exact (no_return hp edge side hx nz ray hR (o.cut_zero edge v)).elim

theorem stay_right (hp : Positive T.faces (Mesh.placement p))
    (edge : T.shares z h) (side : H (p h - p z) < 0) (hx : 0 ≤ H (vec p z X))
    (nz : X ≠ T.atLabel z) (neg : T.sweep (o.cut h) X < 0)
    (ray : T.between 0 p (T.atLabel z) Y X) : T.sweep (o.cut h) Y < 0 := by
  rcases lt_trichotomy (T.sweep (o.cut h) Y) 0 with a|a|a
  · exact a
  · have near : T.between 0 p X Y Y := by
      unfold Mesh.between
      rw [(T.rho_zero 0 p hp Y Y).mpr rfl,add_zero]
    exact (no_return hp edge side hx nz ray near (o.cut_zero edge a)).elim
  · obtain ⟨_,_,q⟩ := T.rho_attains 0 p Y X
    obtain ⟨R,hR,v⟩ := T.sweep_route 0 p (o.cut h) q rfl a neg
    exact (no_return hp edge side hx nz ray (T.between_rev 0 p hR) (o.cut_zero edge v)).elim

end Order
end Oct.Motion.Spoke
