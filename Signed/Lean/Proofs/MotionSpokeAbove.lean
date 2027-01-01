import MotionSpokePath
import MotionSpokeReturn

/-! A chain in the supporting half-plane cannot cross a spoke
whose open ray is strictly on the other side. This remains true
when the final point lies on the supporting line. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}
    {p : V → XY} {z r : V} {H : Form} {x y u : T.Pt}

omit [Fintype V] in
theorem positive_before (hp : Positive T.faces (Mesh.placement p))
    (line : Sight T p x y) (hx : 0 < H (vec p z x)) (hy : 0 ≤ H (vec p z y))
    (visit : T.between 0 p x y u) (ne : u ≠ y) :
    0 < H (vec p z u) := by
  let S := T.surface 0 p hp
  have sum : S.d x u + S.d u y = S.d x y := visit
  have pos : 0 < S.d x y := (add_pos_of_nonneg_of_pos (S.nonneg x u) (S.pos ne)).trans_eq sum
  let t := S.d x u / S.d x y
  have ht : 0 ≤ t := div_nonneg (S.nonneg _ _) pos.le
  have lt : t < 1 := (div_lt_one pos).mpr (by linarith [S.pos ne])
  have eq : T.coords p u - T.coords p x = t • (T.coords p y - T.coords p x) :=
    S.coordinate pos (Eq.symm line) visit
  have mix' : vec p z u = (1-t) • vec p z x + t • vec p z y := by
    unfold vec
    rw [← sub_add_cancel (T.coords p u) (T.coords p x),eq]
    module
  rw [mix',map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) hx) (mul_nonneg ht hy)

theorem nonpositive (side : H (p r - p z) < 0) (s : T.supported u z r) :
    H (vec p z u) ≤ 0 := by
  by_cases eq : u = T.atLabel z
  · simp [eq]
  exact (supported_negative side s eq).le

theorem Above.no_cross (path : Above T p z H x y)
    (hp : Positive T.faces (Mesh.placement p)) (o : Order T z)
    (edge : T.shares z r) (side : H (p r - p z) < 0)
    (start : 0 < T.sweep (o.cut r) x) : 0 ≤ T.sweep (o.cut r) y := by
  induction path with
  | refl => exact start.le
  | @tail u v _ step ih =>
    obtain ⟨line,hu,hv⟩ := step
    have pos := lt_of_le_of_ne ih (fun eq => hu.not_ge
      (nonpositive side (o.cut_zero edge eq.symm)))
    by_contra! neg
    obtain ⟨_,_,q⟩ := T.rho_attains 0 p u v
    obtain ⟨w,on_line,zero⟩ := T.sweep_route 0 p (o.cut r) q rfl pos neg
    have diff : w ≠ v := fun e => neg.ne (e ▸ zero)
    exact (positive_before hp line hu hv on_line diff).not_ge
      (nonpositive side (o.cut_zero edge zero))

omit [Fintype V] in
theorem Above.finish (path : Above T p z H x y) (start : 0 < H (vec p z x)) :
    0 ≤ H (vec p z y) := by
  cases path with
  | refl => exact start.le
  | tail _ step => exact step.2.2

end Oct.Motion.Spoke
