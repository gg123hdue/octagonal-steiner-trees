import MotionAxis

/-! Ordered one-dimensional continuation with a local property for
pairs of adjacent subintervals. The local step only needs one endpoint
to be the centre of its chart, so the two terminal sites do not need
a single chart containing their whole stars. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace Oct.Motion

theorem close_chain (P : ℝ → ℝ → Prop)
    (localStep : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ᶠ t in 𝓝 s, t ∈ Set.Icc (0:ℝ) 1 →
      (t < s → P t s) ∧ (s < t → P s t))
    (join : ∀ s t, 0 < s → s < t → t ≤ 1 → P 0 s → P s t → P 0 t) :
    P 0 1 := by
  let E : Set ℝ := {t | t ∈ Set.Icc (0:ℝ) 1 ∧ (t = 0 ∨ P 0 t)}
  have base : (0:ℝ) ∈ E := ⟨⟨le_rfl,zero_le_one⟩,Or.inl rfl⟩
  have ne : E.Nonempty := ⟨0,base⟩
  have bound : ∀ x ∈ E, x ≤ 1 := fun _ h => h.1.2
  have bd : BddAbove E := ⟨1,bound⟩
  let s := sSup E
  have lo : 0 ≤ s := le_csSup bd base
  have hi : s ≤ 1 := csSup_le ne bound
  obtain ⟨r,hr,within⟩ := Metric.eventually_nhds_iff.mp (localStep s ⟨lo,hi⟩)
  have atSup : s = 0 ∨ P 0 s := by
    by_cases hz : s = 0
    · exact Or.inl hz
    obtain ⟨t,ht,hgt⟩ := exists_lt_of_lt_csSup ne (show s - r < s from sub_lt_self _ hr)
    have hle : t ≤ s := le_csSup bd ht
    rcases hle.eq_or_lt with he|hl
    · exact he ▸ ht.2
    have d : dist t s < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hl)]
      linarith
    have step := (within d ht.1).1 hl
    by_cases tz : t = 0
    · exact Or.inr (tz ▸ step)
    exact Or.inr (join t s (lt_of_le_of_ne ht.1.1 (Ne.symm tz)) hl hi (ht.2.resolve_left tz) step)
  have eq : s = 1 := by
    by_contra bad
    obtain ⟨t,st,hu⟩ := exists_between (lt_min (lt_of_le_of_ne hi bad)
      (show s < s+r from lt_add_of_pos_right _ hr))
    obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hu
    have d : dist t s < r := by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr st)]; linarith
    have mem : t ∈ Set.Icc (0:ℝ) 1 := ⟨lo.trans st.le,hu₁.le⟩
    have step := (within d mem).2 st
    have total : P 0 t := by
      by_cases h : s = 0
      · exact h ▸ step
      exact join s t (lt_of_le_of_ne lo (Ne.symm h)) st hu₁.le (atSup.resolve_left h) step
    exact (not_le.mpr st) (le_csSup bd (show t ∈ E from ⟨mem,Or.inr total⟩))
  rw [eq] at atSup
  exact atSup.resolve_left one_ne_zero

end Oct.Motion
