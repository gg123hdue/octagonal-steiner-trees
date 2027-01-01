import MotionSpokeAbove
import MotionSpokeActive

/-! Exclusion of a return through the apex, including the case
of a contact along the supporting line of the model hull. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.MST Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {z : V} {H : Form} {A B C : T.Pt}

theorem avoid (hp : Positive T.faces (Mesh.placement p)) (ne : T.atLabel z ≠ C)
    (start : 0 < H (vec p z A)) (path : Above T p z H A C)
    (lineA : Sight T p (T.atLabel z) A) (lineC : Sight T p (T.atLabel z) C)
    (on_arm : T.between 0 p (T.atLabel z) A B) (nz : T.atLabel z ≠ B) :
    ¬ T.between 0 p B C (T.atLabel z) := by
  intro joint
  let S := T.surface 0 p hp
  obtain ⟨f,X,zf,hx,nx,rx⟩ := seed_ray p nz
  obtain ⟨g,Y,zg,hy,ny,ry⟩ := seed_ray p ne
  have all := S.reverse_on (S.on_extend (S.reverse_on on_arm) (S.reverse_on rx)).2
  obtain ⟨s,hs,ex⟩ := along hp all nx (Eq.symm lineA)
  obtain ⟨t,ht,ey⟩ := along hp ry ny (Eq.symm lineC)
  have px : 0 < H (vec p z X) := by
    rw [ex,map_smul,smul_eq_mul]
    exact mul_pos hs start
  have py : 0 ≤ H (vec p z Y) := by
    rw [ey,map_smul,smul_eq_mul]
    exact mul_nonneg ht.le (path.finish start)
  have zx := (S.on_extend (S.reverse_on joint) rx).1
  have on_pair := (S.on_extend (S.reverse_on zx) ry).1
  obtain ⟨o,r,edge,side,lo,hi⟩ := separate hp zf zg hx hy px py ny
    (hide hp zf zg hx hy ny px py on_pair)
  exact (path.no_cross hp o edge side (o.stay_left hp edge side px.le nx lo all)).not_gt
    (o.stay_right hp edge side py ny hi ry)

end Oct.Motion.Spoke
