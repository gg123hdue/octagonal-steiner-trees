import MotionDirections
import OctLatticeGlobal
import Mathlib.Data.Fintype.Card
/-! Strict mixed-direction shortcuts by convex interpolation, without passing to derivatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

abbrev V := ℝ × ℝ
abbrev Code := Bool × Colour
def axis (t : ℝ) (c : Code) := signed c.1 (ray t c.2)

theorem unit {t : ℝ} (h₀ : 0≤t) (h₁ : t≤1) (c : Code) :
    N (axis t c)=1 := by
  rw [axis,N_signed,Oct.Motion.ray_unit h₀ h₁]

theorem two_q : 2*q<1 := by unfold q;linarith [r_hi]

theorem small_chords :
    N (ray 0 0 + ray 0 1) = 2*q ∧
    N (ray 1 2 + ray 1 0) = 2*q ∧
    N (ray 0 2 + ray 0 1) = 2*q := by
  have h : 0≤1-u := by linarith [u_lt]
  have order : 1-u≤u := by linarith [u_gt]
  have eq : u+q*(1-u)=2*q := by unfold q u; nlinarith [r_sq]
  have a : N (1-u,u) = 2*q := by
    simp only [N,abs_of_nonneg h,abs_of_pos u_pos,max_eq_right order,min_eq_left order,eq]
  have b : N (1-u,-u) = 2*q := by simpa [N] using a
  have c : N (-u,-(1-u)) = 2*q := by
    simp only [N,abs_neg,abs_of_nonneg h,abs_of_pos u_pos,max_eq_left order,min_eq_right order,eq]
  refine ⟨?_,?_,?_⟩
  · rw [←a];congr 1;apply Prod.ext <;> simp [ray]; ring
  · rw [←b];congr 1;apply Prod.ext <;> simp [ray] <;> ring
  · rw [←c];congr 1;apply Prod.ext <;> simp [ray]; ring

theorem combo_lt {v w : V} {a : ℝ}
    (ha : 0<a) (ha' : a≤1) (hv : N v=1) (hw : N w=2*q) :
    N ((1-a) • v + a • w) < 1 := by
  apply lt_of_le_of_lt (N_add_le _ _)
  rw [N_smul,N_smul,abs_of_nonneg (sub_nonneg.mpr ha'),abs_of_pos ha,hv,hw]
  nlinarith [two_q]

theorem shortcut_20 {t : ℝ} (h₀ : 0<t) (h₁ : t≤1) :
    N (ray t 2 + t • ray t 0)<1 := by
  have e : ray t 2 + t • ray t 0 =
      (1-t) • ray 0 2 + t • (ray 1 2 + ray 1 0) := by
    apply Prod.ext <;> simp [ray] <;> ring
  rw [e]
  exact combo_lt h₀ h₁ (Oct.Motion.ray_unit le_rfl zero_le_one 2) small_chords.2.1

theorem shortcut_21 {t : ℝ} (h₀ : 0≤t) (h₁ : t<1) :
    N (ray t 2 + (1-t) • ray t 1)<1 := by
  have e : ray t 2 + (1-t) • ray t 1 =
      (1-(1-t)) • ray 1 2 + (1-t) • (ray 0 2 + ray 0 1) := by
    apply Prod.ext <;> simp [ray]; ring
  rw [e]
  exact combo_lt (sub_pos.mpr h₁) (by linarith)
    (Oct.Motion.ray_unit zero_le_one le_rfl 2) small_chords.2.2

variable {ι : Type*} {t : ℝ} {d : ι → Code}

/-- Positive pieces inside one plane or convex half-plane chart.
One can trim the first piece up to distance a and reattach it by
a straight chord to the second piece at distance b. The second piece
is unchanged. -/
structure Star (t : ℝ) (d : ι → Code) where
  lower : 0≤t
  upper : t≤1
  length : ι → ℝ
  positive : ∀ i, 0<length i
  clip : ∀ i j, i≠j → ∀ a b : ℝ, 0≤a → a≤length i → 0≤b → b≤length j →
      length i ≤ N ((length i-a) • axis t (d i)) +
                 N (a • axis t (d i)-b • axis t (d j))

namespace Star
variable (S : Star t d)
include S

theorem chord {i j : ι} (h : i≠j) {b : ℝ} (hb : 0≤b) (hu : b≤1) :
    1≤N (axis t (d i) - b • axis t (d j)) := by
  let a := min (S.length i) (S.length j)
  have p : 0<a := lt_min (S.positive i) (S.positive j)
  have l : a ≤ S.length i := min_le_left _ _
  have m : a*b ≤ S.length j :=
    (mul_le_of_le_one_right p.le hu).trans (min_le_right _ _)
  have hclip := S.clip i j h a (a*b) p.le l (mul_nonneg p.le hb) m
  rw [N_smul,unit S.lower S.upper,abs_of_nonneg (sub_nonneg.mpr l),
    ←smul_smul,←smul_sub,N_smul,abs_of_pos p] at hclip
  exact le_of_mul_le_mul_left (by linarith) p

theorem injective : Function.Injective d := by
  intro i j eq
  by_contra he
  have v := S.chord he zero_le_one le_rfl
  norm_num [eq] at v

theorem unlike {i j : ι} (h : (d i).1≠(d j).1) {b : ℝ} (hb : 0≤b) (hu : b≤1) :
    1 ≤ N (ray t (d i).2 + b • ray t (d j).2) := by
  have v := S.chord (i:=i) (j:=j) (by intro h';subst j;contradiction) hb hu
  have eq : axis t (d i) - b • axis t (d j) =
      signed (d i).1 (ray t (d i).2 + b • ray t (d j).2) := by
    unfold axis
    cases a : (d i).1 <;> cases c : (d j).1 <;> simp [a,c] at h
    · simp [signed,sub_eq_add_neg,add_comm]
    · simp [signed]
  rwa [eq,N_signed] at v

theorem block01 {i j : ι} (h : (d i).1≠(d j).1)
    (hi : (d i).2=0) (hj : (d j).2=1) : False := by
  have e := S.unlike h zero_le_one le_rfl
  rw [hi,hj,one_smul] at e
  exact not_le_of_gt (small_chords.1.trans_lt two_q) e

theorem block20 {i j : ι} (ht : 0<t) (h : (d i).1≠(d j).1)
    (hi : (d i).2=2) (hj : (d j).2=0) : False := by
  have e := S.unlike h ht.le S.upper
  rw [hi,hj] at e
  exact not_le.mpr (shortcut_20 ht S.upper) e

theorem block21 {i j : ι} (ht : t<1) (h : (d i).1≠(d j).1)
    (hi : (d i).2=2) (hj : (d j).2=1) : False := by
  have e := S.unlike h (sub_nonneg.mpr ht.le) (by linarith [S.lower])
  rw [hi,hj] at e
  exact not_le.mpr (shortcut_21 S.lower ht) e
end Star

end Oct.Bridge.Collapse
