import OctLatticeCompass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
Euclidean bearings in units of pi/4 for compass rays and the interior of each sector.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Real

/-- Bearings in eighths of a full turn, using the actual Euclidean
sine and cosine. The positive scale is a Euclidean radius. -/
def Bearing (v : ℝ × ℝ) (b : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ v.1 = ρ*cos (b*(π/4)) ∧ v.2 = ρ*sin (b*(π/4))

def Corner (v w : ℝ × ℝ) (a : ℝ) : Prop :=
  0 < a ∧ a < 4 ∧ ∃ b, Bearing v b ∧ Bearing w (b+a)

def fraction (g : ℕ) (v : ℝ × ℝ) :=
  arctan ((spin g v).2 / (spin g v).1) / (π/4)

variable {x y : ℝ × ℝ} {a : ℝ} {g : ℕ}

theorem Bearing.smul (h : Bearing x a) {t : ℝ} (ht : 0 < t) : Bearing (t • x) a := by
  obtain ⟨l,hl,hx,hy⟩ := h
  exact ⟨t*l,mul_pos ht hl,by simp [hx,mul_assoc],by simp [hy,mul_assoc]⟩

theorem Bearing.turn_ccw (h : Bearing x a) : Bearing (turn x) (1+a) := by
  obtain ⟨l,hl,hx,hy⟩ := h
  refine ⟨l,hl,?_,?_⟩ <;>
    simp only [turn,hx,hy,add_mul,one_mul,cos_add,sin_add,cos_pi_div_four,sin_pi_div_four,u,r] <;>
    ring

theorem turn_cw (x : ℝ × ℝ) : turn (cw x) = x := by
  apply Prod.ext <;> simp [turn,cw,u]
  · linear_combination x.1*r_sq/2
  · linear_combination x.2*r_sq/2

theorem Bearing.unspin (h : Bearing (spin g x) a) : Bearing x (g+a) := by
  induction g generalizing a with
  | zero => simpa [spin] using h
  | succ g ih =>
    have he := h.turn_ccw
    rw [spin,turn_cw] at he
    rw [Nat.cast_succ,add_assoc]
    exact ih he

theorem Bearing.lap (h : Bearing x a) : Bearing x (a+8) := by
  obtain ⟨l,hl,hx,hy⟩ := h
  rw [Bearing,show (a+8)*(π/4) = a*(π/4)+2*π by ring,cos_add_two_pi,sin_add_two_pi]
  exact ⟨l,hl,hx,hy⟩

theorem Bearing.lift {d n : ℕ} (he : n%8=d) (h : Bearing x (d+a)) :
    Bearing x (n+a) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 8
    · rw [Nat.mod_eq_of_lt hn] at he
      rwa [he]
    have hl := (ih (n-8) (by omega) (by omega)).lap
    rw [Nat.cast_sub (by omega : 8 ≤ n),Nat.cast_ofNat,
      show (n:ℝ)-8+a+8 = n+a by ring] at hl
    exact hl

theorem InSector.bounds (h : InSector g x) :
    0 < fraction g x ∧ fraction g x < 1 := by
  have hp := h.1.trans h.2
  have hj : 0 < π/4 := by linarith [pi_pos]
  unfold fraction
  refine ⟨div_pos (arctan_pos.mpr (div_pos h.1 hp)) hj,?_⟩
  rw [div_lt_one hj,← arctan_one,arctan_lt_arctan_iff,div_lt_one hp]
  exact h.2

theorem InSector.bearing (h : InSector g x) : Bearing x (g + fraction g x) := by
  apply Bearing.unspin
  let s := (spin g x).2 / (spin g x).1
  have hx := h.1.trans h.2
  have hc := cos_arctan_pos s
  have hπ : 0 < π/4 := by linarith [pi_pos]
  have he : fraction g x * (π/4) = arctan s := div_mul_cancel₀ _ hπ.ne'
  refine ⟨(spin g x).1 / cos (arctan s),div_pos hx hc,?_,?_⟩
  · rw [he,div_mul_cancel₀ _ hc.ne']
  · rw [he,div_mul_eq_mul_div,mul_div_assoc,← tan_eq_sin_div_cos,tan_arctan]
    exact (mul_div_cancel₀ _ hx.ne').symm

theorem compass_bearing (hg : g < 8) : Bearing (compass g) g := by
  have he : Bearing (spin g (compass g)) 0 := by
    rw [spin_compass hg hg,show (g+8-g)%8 = 0 by omega]
    exact ⟨1,by norm_num,by simp [compass],by simp [compass]⟩
  simpa using he.unspin

theorem fraction_opposite (g : ℕ) (x : ℝ × ℝ) :
    fraction ((g+4)%8) (-x) = fraction g x := by
  rw [fraction,spin_mod8,spin_sum,spin_four,neg_neg]
  rfl

theorem sector_corner {d n : ℕ} (h : InSector g x) (k : InSector d y)
    (hl : 1 ≤ n) (hu : n ≤ 2) (e : (g+n)%8=d) :
    Corner x y (n+fraction d y-fraction g x) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hl
  have b : (n:ℝ) ≤ 2 := by exact_mod_cast hu
  refine ⟨by linarith [h.bounds,k.bounds],by linarith [h.bounds,k.bounds],
    _,h.bearing,?_⟩
  have angle := Bearing.lift e k.bearing
  rw [Nat.cast_add] at angle
  convert angle using 1
  ring

theorem split_corner {d n k : ℕ} {v : ℝ × ℝ} {l : ℝ}
    (h : InSector g x) (j : InSector d y) (hg : g<8) (hd : d<8) (hk : k<8)
    (hn : n ≤ 2) (e : (g+n)%8=d) (hl : 0 < l) (hv : v = l • compass k)
    (cell : Between x v y) :
    let a := (k+8-g)%8
    1 ≤ a ∧ a ≤ n ∧
    Corner x v ((a:ℝ)-fraction g x) ∧ Corner v y ((n:ℝ)-a+fraction d y) := by
  rw [hv] at cell ⊢
  let a := (k+8-g)%8
  have ha : 1 ≤ a ∧ a ≤ n := (cone_iff hg hd hk h j hn
    (e.trans (Nat.mod_eq_of_lt hd).symm)).mp (cell.unscale hl)
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have h2 : (a:ℝ) ≤ n := by exact_mod_cast ha.2
  have h3 : (n:ℝ) ≤ 2 := by exact_mod_cast hn
  have hu : (g+a)%8 = k := by unfold a; omega
  have hr : Bearing (l • compass k) ((g:ℝ)+a) := by
    have hr := (compass_bearing hk).smul hl
    have he : Bearing (l • compass k) ((k:ℝ)+0) := by simpa using hr
    simpa using Bearing.lift hu he
  have hy := Bearing.lift e j.bearing
  rw [Nat.cast_add] at hy
  change 1 ≤ a ∧ a ≤ n ∧ Corner _ _ ((a:ℝ)-fraction g x) ∧
    Corner _ _ ((n:ℝ)-a+fraction d y)
  refine ⟨ha.1,ha.2,⟨by linarith [h.bounds],by linarith [h.bounds],
    _,h.bearing,?_⟩,⟨by linarith [j.bounds],by linarith [j.bounds],_,hr,?_⟩⟩
  · convert hr using 1; ring
  · convert hy using 1; ring

end
end Oct.Lattice
