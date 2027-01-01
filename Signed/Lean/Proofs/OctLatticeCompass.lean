import OctLatticeGlobal

/-!
Compass-ray membership in a developed angular fan.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

def compass : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | 1 => (u,u)
  | 2 => (0,1)
  | 3 => (-u,u)
  | 4 => (-1,0)
  | 5 => (-u,-u)
  | 6 => (0,-1)
  | _ => (u,-u)

theorem compass_pure (b : Bool) (i : Fin 3) :
    compass (direction b i) = signed b (pureRay i) := by
  cases b <;> fin_cases i <;> norm_num [direction,compass,signed,pureRay]

private theorem angles {n : ℕ} (hn : n < 8) :
    n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega

theorem cw_compass {d : ℕ} (hd : d < 8) :
    cw (compass d) = compass ((d+7)%8) := by
  rcases angles hd with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    apply Prod.ext <;> norm_num [cw,compass,u] <;> nlinarith only [r_sq]

theorem spin_compass {g d : ℕ} (hg : g < 8) (hd : d < 8) :
    spin g (compass d) = compass ((d+8-g)%8) := by
  induction g with
  | zero => rw [show (d+8-0)%8 = d by omega]; rfl
  | succ g ih =>
    rw [spin,ih (by omega),cw_compass (by omega)]
    congr 1
    omega

/-- The two closed tests are already strict. A compass ray cannot be a
positive or negative multiple of a vector in an open octagonal sector. -/
theorem sector_sign {g d : ℕ} {x : ℝ × ℝ} (hg : g < 8) (hd : d < 8)
    (hx : InSector g x) :
    (1 ≤ (d+8-g)%8 ∧ (d+8-g)%8 ≤ 4 ∧ 0 < det x (compass d)) ∨
    (((d+8-g)%8 = 0 ∨ 5 ≤ (d+8-g)%8) ∧ det x (compass d) < 0) := by
  rw [← spin_det g,spin_compass hg hd]
  let y := spin g x
  have hv : 0 < y.2 := hx.1
  have hw : y.2 < y.1 := hx.2
  have hu := mul_lt_mul_of_pos_right hw u_pos
  have hz := mul_pos hv u_pos
  generalize he : (d+8-g)%8 = n
  have hn : n < 8 := by omega
  rcases angles hn with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    norm_num [compass,det] <;> linarith only [hu,hz,hv,hw]

/-- A closed cone test uses real determinants. -/
def Between (a w b : ℝ × ℝ) : Prop := 0 ≤ det a w ∧ 0 ≤ det w b

theorem Between.unscale {a w b : ℝ × ℝ} {l : ℝ} (h : Between a (l • w) b)
    (hl : 0 < l) : Between a w b := by
  have hx : det a (l • w) = l*det a w := by simp [det]; ring
  have hy : det (l • w) b = l*det w b := by simp [det]; ring
  unfold Between at h
  rw [hx,hy] at h
  exact ⟨nonneg_of_mul_nonneg_right h.1 hl,nonneg_of_mul_nonneg_right h.2 hl⟩

theorem cone_iff {a b : ℝ × ℝ} {g h d k : ℕ} (hg : g < 8) (hh : h < 8)
    (hd : d < 8) (ha : InSector g a) (hb : InSector h b)
    (hw : k ≤ 2) (he : (g+k)%8 = h%8) :
    Between a (compass d) b ↔ 1 ≤ (d+8-g)%8 ∧ (d+8-g)%8 ≤ k := by
  have rev : det (compass d) b = -det b (compass d) := by unfold det; ring
  unfold Between
  rw [rev,neg_nonneg]
  rcases sector_sign hg hd ha with ⟨h1,h2,h3⟩|⟨h1,h3⟩ <;>
    rcases sector_sign hh hd hb with ⟨h4,h5,h6⟩|⟨h4,h6⟩
  · exact iff_of_false (fun w => h6.not_ge w.2) (by omega)
  · exact iff_of_true ⟨h3.le,h6.le⟩ (by omega)
  · exact iff_of_false (fun w => h3.not_ge w.1) (by omega)
  · exact iff_of_false (fun w => h3.not_ge w.1) (by omega)

end
end Oct.Lattice
