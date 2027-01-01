import MotionSpokeReturn

/-! A nonzero change of supporting covectors at a shortest-route
label gives a strictly negative spoke. It separates the whole set
of possible predecessor labels from the target in the abstract disk. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {a b z y : V} {p : V → XY} {H : Form}

theorem bend (hp : Positive T.faces (Mesh.placement p)) (az : a ≠ z) (zy : z ≠ y)
    (jump : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z))
    (follow : T.between 0 p (T.atLabel z) (T.atLabel b) (T.atLabel y))
    (lineX : Direct p (T.atLabel a) (T.atLabel z))
    (lineY : Direct p (T.atLabel z) (T.atLabel y))
    (hu : 0 < H (p a - p z)) (hv : 0 ≤ H (p y - p z)) :
    ∃ (o : Order T z) (r : V), T.shares z r ∧ H (p r - p z) < 0 ∧ o.cut r b < 0 ∧
      ∀ i : V, T.between 0 p (T.atLabel i) (T.atLabel b) (T.atLabel a) → 0 < o.cut r i := by
  let S := T.surface 0 p hp
  obtain ⟨f,X,zf,hx,nx,rx⟩ := seed_ray p (T.at_inj.ne az.symm)
  obtain ⟨g,Y,zg,hy,ny,ry⟩ := seed_ray p (T.at_inj.ne zy)
  obtain ⟨s,hs,ex⟩ := along hp rx nx (S.rev lineX)
  obtain ⟨t,ht,ey⟩ := along hp ry ny lineY
  have px : 0 < H (vec p z X) := by
    rw [ex,vec_label,map_smul,smul_eq_mul]
    exact mul_pos hs hu
  have py : 0 ≤ H (vec p z Y) := by
    rw [ey,vec_label,map_smul,smul_eq_mul]
    exact mul_nonneg ht.le hv
  have zy' := (S.on_extend jump follow).1
  have zx' := (S.on_extend (S.reverse_on zy') rx).1
  have on_pair := (S.on_extend (S.reverse_on zx') ry).1
  obtain ⟨o,r,edge,side,lo,hi⟩ := separate hp zf zg hx hy px py ny
    (hide hp zf zg hx hy ny px py on_pair)
  refine ⟨o,r,edge,side,?_,?_⟩
  · rw [← T.sweep_label (o.cut r) b]
    exact o.stay_right hp edge side py ny hi
      (S.reverse_on (S.on_extend (S.reverse_on follow) (S.reverse_on ry)).2)
  · intro i earlier
    rw [← T.sweep_label (o.cut r) i]
    exact o.stay_left hp edge side px.le nx lo
      (S.reverse_on (S.on_extend (S.on_extend earlier jump).1 (S.reverse_on rx)).2)

end Oct.Motion.Spoke
