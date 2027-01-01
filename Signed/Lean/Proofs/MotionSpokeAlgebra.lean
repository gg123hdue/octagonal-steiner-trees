import MotionTiltMetric
import BridgeFixedPrice

/-! A local bend certificate. The first lemma propagates the sign of
a turn through any fan contained in one closed half-plane, allowing
the final ray to lie on its boundary. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth
namespace Oct.Motion.Spoke

abbrev Form := XY →ₗ[ℝ] ℝ

theorem expand (u w v : XY) :
    det u v • w = det w v • u + det u w • v := by
  ext <;> simp [det] <;> ring

theorem step {u w v : XY} {H : Form}
    (hu : 0 < H u) (hw : 0 ≤ H w) (hv : 0 ≤ H v)
    (coherent : 0 < det u w * det w v) :
    0 < det u v * det w v ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ w = a • u + b • v := by
  have e := congrArg H (expand u w v)
  simp only [map_smul,map_add,smul_eq_mul] at e
  have ne : det w v ≠ 0 := (mul_ne_zero_iff.mp coherent.ne').2
  have pos : 0 < det u v * det w v := by
    have f : 0 < H w * (det u v * det w v) := by
      calc
        _ < H u * (det w v)^2 + H v * (det u w * det w v) :=
          add_pos_of_pos_of_nonneg (mul_pos hu (sq_pos_of_ne_zero ne))
            (mul_nonneg hv coherent.le)
        _ = H w * (det u v * det w v) := by
          linear_combination -(det w v) * e
    exact pos_of_mul_pos_right f hw
  have nz := (mul_ne_zero_iff.mp pos.ne').1
  have a : 0 < det w v / det u v := by
    rw [div_pos_iff]
    exact (mul_pos_iff.mp (by rwa [mul_comm] : 0 < det w v * det u v))
  have b : 0 < det u w / det u v := by
    have e' : 0 < det u w * det u v := by
      apply pos_of_mul_pos_left _ (sq_nonneg (det w v))
      convert mul_pos coherent pos using 1
      ring
    rw [div_pos_iff]
    exact mul_pos_iff.mp e'
  refine ⟨pos,_,_,a,b,?_⟩
  apply smul_right_injective _ nz
  dsimp only
  rw [expand,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz]

theorem middle {a b s t : ℝ} {u w v : XY}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (hw : w = a • u + b • v) :
    ∃ r k : ℝ, 0 < r ∧ r ≤ s / a ∧ 0 ≤ k ∧ k ≤ 1 ∧
      r • w = mix k (s • u) (t • v) := by
  let d := b*s + a*t
  have hd : 0 < d := by unfold d; positivity
  refine ⟨s*t/d,b*s/d,by positivity,?_,by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ hd ha]
    unfold d
    nlinarith [mul_pos hb (sq_pos_of_pos hs)]
  · rw [div_le_one hd]
    exact le_add_of_nonneg_right (mul_pos ha ht).le
  · rw [hw,smul_add,mix,smul_smul,smul_smul,smul_smul,smul_smul]
    congr 2 <;> field_simp
    unfold d
    ring

theorem split_cost (n : ℕ) {x y z : XY} {t : ℝ}
    (lo : 0 ≤ t) (hi : t ≤ 1) (hz : z = mix t x y) :
    G n (x-z) + G n (z-y) = G n (x-y) := by
  have a : x-z = t • (x-y) := by rw [hz]; unfold mix; module
  have b : z-y = (1-t) • (x-y) := by rw [hz]; unfold mix; module
  rw [a,b,G_smul,G_smul,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
  ring

end Oct.Motion.Spoke
