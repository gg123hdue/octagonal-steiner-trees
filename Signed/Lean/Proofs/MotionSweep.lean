import MotionChart

/-! A linear function of the abstract barycentric coordinates has a
zero on a minimizing itinerary when its endpoint signs differ. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V) (n : ℕ) (p : V → XY)

def between (x y z : T.Pt) := T.rho n p x z + T.rho n p z y = T.rho n p x y

theorem between_rev {x y z : T.Pt} (h : T.between n p x y z) : T.between n p y x z := by
  unfold between
  have sym (a b : T.Pt) : T.rho n p a b = T.rho n p b a := (T.reaches n p a b).comm
  rw [sym y z, sym z x, sym y x, add_comm]
  exact h

theorem on_mix {f : Face T.faces} {x y z : T.Pt} (hx : x ∈ panel T.faces f)
    (hy : y ∈ panel T.faces f) (hz : z ∈ panel T.faces f)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (h : T.coords p z = mix t (T.coords p x) (T.coords p y)) : T.between n p x y z := by
  unfold between
  rw [T.on_panel n p hx hz, T.on_panel n p hz hy, T.on_panel n p hx hy, h]
  let a := T.coords p x
  let b := T.coords p y
  have he : a - mix t a b = t • (a-b) := by unfold mix; rw [sub_smul, one_smul, smul_sub]; abel
  have hf : mix t a b - b = (1-t) • (a-b) := by
    unfold mix
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  change G n (a - mix t a b) + G n (mix t a b - b) = G n (a-b)
  rw [he, hf, G_smul, G_smul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr hu)]
  ring

variable [Fintype V]

def sweep (w : V → ℝ) (x : T.Pt) := ∑ i, w i * x.val i

theorem sweep_label (w : V → ℝ) (i : V) : T.sweep w (T.atLabel i) = w i := by
  change ∑ j, w j * dirac i j = w i
  simp [dirac]

theorem sweep_mix (w : V → ℝ) {x y z : T.Pt} {t : ℝ}
    (h : z.val = mix t x.val y.val) :
    T.sweep w z = (1-t)*T.sweep w x + t*T.sweep w y := by
  unfold sweep
  rw [h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mix]
  ring

theorem sweep_route (w : V → ℝ) {x y : T.Pt} {l : List (Face T.faces)} {c : ℝ}
    (q : Route (panel T.faces) (T.smooth n p) x y l c)
    (h : c = T.rho n p x y) (hx : 0 < T.sweep w x) (hy : T.sweep w y < 0) :
    ∃ z, T.between n p x y z ∧ T.sweep w z = 0 := by
  induction q with
  | nil => linarith
  | @step x u y l c f a b q ih =>
    have edge : T.rho n p x u = dist (T.smooth n p x) (T.smooth n p u) := T.on_panel n p a b
    rw [← edge] at h
    have tail : T.rho n p u y = c := le_antisymm q.bound (by linarith [T.triangle n p x u y])
    rcases lt_or_ge 0 (T.sweep w u) with pos | neg
    · obtain ⟨z,hz,e⟩ := ih tail.symm pos hy
      refine ⟨z,?_,e⟩
      unfold between at *
      linarith [T.triangle n p x z y,T.triangle n p x u z]
    · have d : 0 < T.sweep w x - T.sweep w u := by linarith
      let t := T.sweep w x / (T.sweep w x - T.sweep w u)
      have ht := (div_pos hx d).le
      have hu : t ≤ 1 := (div_le_one d).mpr (by linarith)
      obtain ⟨z,hz,e,a'⟩ := T.blend p ht hu a b
      have hmix := T.on_mix n p a b hz ht hu a'
      refine ⟨z,?_,?_⟩
      · unfold between at *
        linarith [T.triangle n p x z y,T.triangle n p z u y]
      · rw [T.sweep_mix w e]
        field_simp
        ring

theorem sweep_zero (w : V → ℝ) (i j : V) (hi : 0 < w i) (hj : w j < 0) :
    ∃ z, T.between n p (T.atLabel i) (T.atLabel j) z ∧ T.sweep w z = 0 := by
  obtain ⟨_,_,q⟩ := T.rho_attains n p (T.atLabel i) (T.atLabel j)
  exact T.sweep_route n p w q rfl (by rwa [T.sweep_label]) (by rwa [T.sweep_label])

end Oct.Motion.Mesh
