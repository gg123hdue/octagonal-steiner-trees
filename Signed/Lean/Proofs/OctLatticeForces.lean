import OctLatticeChart
import Mathlib.Tactic.FinCases

/-!
The regular octagon polar and the exact balanced family on a vertex tripod.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def Supports (v f : ℝ × ℝ) : Prop := dot f v = N v ∧ Polar f

theorem polar_iff {f : ℝ × ℝ} :
    Polar f ↔ |f.1| ≤ 1 ∧ |f.2| ≤ 1 ∧ |f.1|+|f.2| ≤ 1+q := by
  constructor
  · intro hf
    obtain ⟨a,ha,he⟩ := sign_witness f.1
    obtain ⟨b,hb,hg⟩ := sign_witness f.2
    rw [mul_comm] at he hg
    exact ⟨by simpa [dot,N,ha,he] using hf (a,0),
      by simpa [dot,N,hb,hg] using hf (0,b),
      by simpa [dot,N,ha,hb,he,hg] using hf (a,b)⟩
  rintro ⟨hx,hy,hxy⟩ v
  have hm : dot f v ≤ |f.1| * |v.1| + |f.2| * |v.2| := by
    simpa only [dot, abs_mul] using add_le_add (le_abs_self (f.1*v.1)) (le_abs_self (f.2*v.2))
  rcases le_total |v.2| |v.1| with h|h
  · have h1 := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h)
    have h2 := mul_le_mul_of_nonneg_right hxy (abs_nonneg v.2)
    linarith only [hm,h1,h2,N_major_x v]
  · have h1 := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h)
    have h2 := mul_le_mul_of_nonneg_right hxy (abs_nonneg v.1)
    linarith only [hm,h1,h2,N_major_y v]

theorem Supports.neg {v f : ℝ × ℝ} (h : Supports v f) : Supports (-v) (-f) := by
  constructor
  · simpa [dot] using h.1
  · intro w
    have hw := h.2 (-w)
    simp only [N_neg,dot_neg] at hw
    have he : dot (-f) w = -dot f w := by simp [dot]; ring
    rw [he]
    exact hw

theorem Supports.unscale {t : ℝ} {v f : ℝ × ℝ} (ht : 0 < t)
    (h : Supports (t • v) f) : Supports v f := by
  refine ⟨mul_left_cancel₀ ht.ne' ?_,h.2⟩
  have he : dot f (t • v) = t*dot f v := by simp [dot]; ring
  rw [← he,h.1,N_smul,abs_of_pos ht]

def pureRay : Fin 3 → ℝ × ℝ
  | 0 => (1,0)
  | 1 => (-u,u)
  | _ => (0,-1)

def force (t : ℝ) : Fin 3 → ℝ × ℝ
  | 0 => (1,t)
  | 1 => (-q-t,1-t)
  | _ => (t-2+r,-1)

def Balanced (F : Fin 3 → ℝ × ℝ) : Prop :=
  (∀ i, Supports (pureRay i) (F i)) ∧ F 0 + F 1 + F 2 = 0

theorem pure_unit (i : Fin 3) : N (pureRay i) = 1 := by
  fin_cases i
  · norm_num [pureRay,N]
  · simp [pureRay,N,abs_of_pos u_pos]
    linarith [qu]
  · norm_num [pureRay,N]

theorem force_injective (i : Fin 3) {s t : ℝ} (h : force s i = force t i) : s=t := by
  fin_cases i <;> simp [force] at h <;> linarith

theorem Balanced.classify {F : Fin 3 → ℝ × ℝ} (h : Balanced F) :
    ∃ t, (q^2 ≤ t ∧ t ≤ q) ∧ F = force t := by
  have hf (i : Fin 3) := (h.1 i).1.trans (pure_unit i)
  have e0 : (F 0).1 = 1 := by simpa [dot,pureRay] using hf 0
  have e1 : (F 1).2 - (F 1).1 = r := by
    have hu := hf 1
    simp [dot,pureRay] at hu
    apply mul_left_cancel₀ u_pos.ne'
    linarith only [hu,ru]
  have e2 : (F 2).2 = -1 := by
    have hh := hf 2
    simp [dot,pureRay] at hh
    linarith
  have hx := congrArg Prod.fst h.2
  have hy := congrArg Prod.snd h.2
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at hx hy
  have t₁ := (h.1 0).2 (1,1)
  have t₂ := (h.1 2).2 (-1,-1)
  simp [N,dot] at t₁ t₂
  refine ⟨(F 0).2,⟨by linarith [q_sq,one_add_q],by linarith⟩,?_⟩
  funext i
  fin_cases i <;> apply Prod.ext <;> simp [force] <;> linarith [one_add_q]

theorem force_balanced {t : ℝ} (h : q^2 ≤ t ∧ t ≤ q) : Balanced (force t) := by
  have h0 := le_trans (sq_nonneg q) h.1
  have h1 : 0 ≤ q+t := add_nonneg q_nn h0
  have h2 : 0 ≤ 1-t := by linarith [q_lt]
  have h3 : t-2+r ≤ 0 := by linarith [one_add_q,r_hi]
  constructor
  · intro i
    refine ⟨?_,polar_iff.mpr ?_⟩
    · rw [pure_unit]
      fin_cases i <;> simp [pureRay,force,dot]
      linarith only [qu]
    · fin_cases i <;>
        simp only [force,Fin.zero_eta,Fin.mk_one,abs_one,abs_neg,abs_of_nonneg h0,
          abs_of_nonneg h2,abs_of_nonpos h3,abs_of_nonpos (show -q-t ≤ 0 by linarith)] <;>
        refine ⟨?_,?_,?_⟩ <;> linarith [q_sq,one_add_q,r_hi,q_pos]
  · apply Prod.ext <;> simp [force]
    linarith [one_add_q]

/-- Reflection in the second diagonal swaps the two outer colours. -/
def flipColour : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | _ => 0

theorem mirror_ray (i : Fin 3) :
    mirror (pureRay i) = pureRay (flipColour i) := by
  fin_cases i <;> simp [mirror,pureRay,flipColour]

theorem mirror_force (i : Fin 3) (t : ℝ) :
    mirror (force t i) = force (2-r-t) (flipColour i) := by
  fin_cases i <;> apply Prod.ext <;> simp [mirror,force,flipColour,q] <;> ring

theorem mirror_bounds {t : ℝ} (h : q^2 ≤ t ∧ t ≤ q) :
    q^2 ≤ 2-r-t ∧ 2-r-t ≤ q := by
  constructor <;> linarith [q_sq,one_add_q]

end
end Oct.Lattice
