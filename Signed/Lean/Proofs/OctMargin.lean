import OctDescent

/-! A uniform strict gap below the first attaining cardinality. If this
fails, compare at thresholds Rⱼ tending up to one from below. The
smaller mark counts have a uniform margin, while a bare cross costs
strictly more than 17/20 of its price. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Margin
open Oct.Marked Oct.MST Oct.Smooth Oct.Motion
open Oct.Extremal Oct.Extremal.Numbering Finset Filter
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {m k j : ℕ} {R : ℝ}


/-- The same coefficient applies to all valid disks, independently of
the number and positions of the unmarked labels. -/
def Gap (m : ℕ) :=
  ∃ b : ℝ, alpha < b ∧ ∀ {W : Type} [DecidableEq W] {D : Complex W}
    {s : Finset (Label D)} {x : W → Vec}, Polygon D → Valid D (dev x) →
    s.card ≤ m → b * plain D s x ≤ cost D s x

def First (m : ℕ) := ¬ Gap m ∧ ∀ k<m, Gap k

theorem first (h : ¬ Gap m) : ∃ k ≤ m, First k := by
  have e : ∃ k, ¬ Gap k := ⟨_,h⟩
  exact ⟨Nat.find e,Nat.find_min' e h,Nat.find_spec e,fun k hk =>
    not_not.mp (Nat.find_min e hk)⟩

theorem First.three (a : First m) : 3 ≤ m := by
  by_contra! e
  apply a.1
  refine ⟨1,alpha_lt_one,?_⟩
  intro W _ D s x g v h
  rw [one_mul]
  exact small g x (by omega)

theorem First.uniform (a : First m) :
    ∃ b : ℝ, alpha < b ∧ ∀ {W : Type} [DecidableEq W] {D : Complex W}
    {s : Finset (Label D)} {x : W → Vec}, Polygon D → Valid D (dev x) →
    s.card < m → b * plain D s x ≤ cost D s x := by
  have e := a.three
  obtain ⟨b,hb,g⟩ := a.2 (m-1) (by omega)
  exact ⟨b,hb,fun h v c => g h v (by omega)⟩

theorem wide : alpha < (17:ℝ)/20 := by
  unfold alpha
  linarith [show Lattice.r < 3/2 by nlinarith [Lattice.r_sq]]

def target (j : ℕ) : ℝ := 1 - 1/((j:ℝ)+2)

theorem target_pos (j : ℕ) : 0 < target j := by
  rw [target,sub_pos,div_lt_iff₀ (by positivity : 0 < (j:ℝ)+2)]
  linarith [(Nat.cast_nonneg (α:=ℝ) j)]

theorem target_lt (j : ℕ) : target j < 1 := sub_lt_self _ (by positivity)

theorem target_limit : Tendsto target atTop (𝓝 1) := by
  have h : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ)) (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  unfold target
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h.inv_tendsto_atTop

theorem test (pos : 0 < R) :
    cost D s x < (alpha/R)*charge D s j x ↔ R * cost D s x < alpha * charge D s j x := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ pos,mul_comm R]

theorem unfold_bad (pos : 0 < R) :
    Bad m j R D x ↔ ∃ t : Finset (Label D), t.card ≤ m ∧
        R * cost D t x < alpha * charge D t j x := by
  simp_rw [← test pos]
  exact Iff.rfl

theorem First.witness (a : First m) (j : ℕ) :
    ∃ k, Witness m j (target j) k := by
  by_contra ne
  apply a.1
  have p := target_pos j
  refine ⟨alpha/target j, (lt_div_iff₀ p).mpr (mul_lt_of_lt_one_right alpha_pos (target_lt j)),?_⟩
  intro W _ C u y g v n
  apply le_of_not_gt
  intro lt
  have e := lt.trans_le (mul_le_mul_of_nonneg_left (bounds g u j y).1
    (div_nonneg alpha_pos.le p.le))
  exact ne ⟨_,W,_,C,y,g,v,rfl,u,n,e⟩

structure Attempt (m j : ℕ) (R : ℝ) (k : ℕ) : Prop where
  base : First m
  posR : 0 < R
  room : alpha * kappa j ≤ (17/20)*R
  subprice : ∀ {W : Type} [DecidableEq W] {D : Complex W}
    {s : Finset (Label D)} {x : W → Vec}, Polygon D → Valid D (dev x) →
    s.card < m → alpha * charge D s j x ≤ R * cost D s x
  exists_bad : Witness m j R k
  earlier : ∀ l < k, ¬Witness m j R l

theorem margin {b : ℝ} (h : alpha < b) :
    ∀ᶠ j in atTop, alpha * kappa j ≤ b * target j := by
  have k := (target_limit.const_mul b).sub (kappa_one.const_mul alpha)
  have pos : 0 < b * 1 - alpha * 1 := by simpa using sub_pos.mpr h
  exact (k.eventually (Ioi_mem_nhds pos)).mono fun _ e => (sub_pos.mp e).le

theorem First.attempt (a : First m) :
    ∀ᶠ j in atTop, ∃ k, Attempt m j (target j) k := by
  obtain ⟨b,hb,g⟩ := a.uniform
  filter_upwards [margin hb,margin wide] with j h room
  have e := a.witness j
  refine ⟨Nat.find e,a,target_pos _,room,?_,Nat.find_spec e,fun _ h => Nat.find_min e h⟩
  intro W _ C u x w v c
  refine le_trans (mul_le_mul_of_nonneg_left (bounds w u j x).2 alpha_pos.le) ?_
  change alpha * (kappa j * plain C u x) ≤ _
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right h (plain_nn w u x)) ?_
  rw [mul_comm b, mul_assoc]
  exact mul_le_mul_of_nonneg_left (g w v c) (target_pos j).le

end Oct.Margin
