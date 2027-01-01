import MotionIntrinsic

/-! Interpolation on an attained itinerary, including shorter steps
of zero cost and points lying on the sides of abstract faces. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V)
  (n : ℕ) (p : V → XY) {x y : T.Pt}

theorem interpolate {f : Face T.faces} (hx : x ∈ panel T.faces f) (hy : y ∈ panel T.faces f)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ z : T.Pt, z ∈ panel T.faces f ∧ T.rho n p x z = t * T.rho n p x y ∧
      T.rho n p z y = (1-t) * T.rho n p x y := by
  let w : V → ℝ := fun i => (1-t) * x.val i + t * y.val i
  have hw : w ∈ simplex f.val := by
    refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hx.1 i))
      (mul_nonneg ht (hy.1 i)), fun i hi => ?_, ?_⟩
    · simp [w, hx.2.1 i hi, hy.2.1 i hi]
    · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2]
      ring
  let z : T.Pt := ⟨w, f.val, f.property, hw⟩
  have hz : z ∈ panel T.faces f := hw
  have eq : T.coords p z = (1-t) • T.coords p x + t • T.coords p y := by
    change ∑ i ∈ vertices T.faces, w i • p i =
      (1-t) • (∑ i ∈ vertices T.faces, x.val i • p i) +
      t • (∑ i ∈ vertices T.faces, y.val i • p i)
    simp only [w, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  refine ⟨z,hz,?_,?_⟩
  · rw [T.on_panel n p hx hz, T.on_panel n p hx hy, eq,
      show T.coords p x - ((1-t) • T.coords p x + t • T.coords p y) =
        t • (T.coords p x - T.coords p y) by rw [sub_smul, one_smul, smul_sub]; abel,
      G_smul, abs_of_nonneg ht]
  · rw [T.on_panel n p hz hy, T.on_panel n p hx hy, eq,
      show (1-t) • T.coords p x + t • T.coords p y - T.coords p y =
        (1-t) • (T.coords p x - T.coords p y) by
        rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel,
      G_smul, abs_of_nonneg (sub_nonneg.mpr hu)]

theorem triangle (x y z : T.Pt) :
    T.rho n p x z ≤ T.rho n p x y + T.rho n p y z :=
  (T.reaches n p x y).triangle (T.reaches n p y z)

theorem divide_route {l : List (Face T.faces)} {c : ℝ}
    (q : Route (panel T.faces) (T.smooth n p) x y l c)
    (h : c = T.rho n p x y) {r : ℝ} (hr : 0 < r) (hu : r < c) :
    ∃ w, T.rho n p x w = r ∧ T.rho n p w y = c-r := by
  induction q generalizing r with
  | nil => linarith
  | @step x z y l c f hx hz q ih =>
    have edge : T.rho n p x z = dist (T.smooth n p x) (T.smooth n p z) :=
      T.on_panel n p hx hz
    rw [← edge] at h hu ⊢
    have tail : T.rho n p z y = c := le_antisymm q.bound (by linarith [T.triangle n p x z y])
    rcases le_or_gt r (T.rho n p x z) with hr' | hr'
    · have pos := hr.trans_le hr'
      obtain ⟨w,_,hw,hw'⟩ := T.interpolate n p hx hz (r / T.rho n p x z)
        (div_nonneg hr.le pos.le) ((div_le_one pos).mpr hr')
      rw [div_mul_cancel₀ _ pos.ne'] at hw
      rw [sub_mul, one_mul, div_mul_cancel₀ _ pos.ne'] at hw'
      exact ⟨w,hw,by linarith [T.triangle n p x w y, T.triangle n p w z y]⟩
    · obtain ⟨w,hw,hw'⟩ := ih tail.symm (sub_pos.mpr hr') (by linarith)
      exact ⟨w,by linarith [T.triangle n p x w y, T.triangle n p x z w],by linarith⟩

theorem divide (x y : T.Pt) (t : ℝ) (ht : 0 < t) (hu : t < 1) :
    ∃ w, T.rho n p x w = t*T.rho n p x y ∧ T.rho n p w y = (1-t)*T.rho n p x y := by
  rcases (T.reaches n p x y).nonneg.eq_or_lt with h|h
  · have hz : T.rho n p x x = 0 := le_antisymm
      (Route.nil (face:=panel T.faces) (dev:=T.smooth n p) x).bound (T.reaches n p x x).nonneg
    change 0 = T.rho n p x y at h
    exact ⟨x, by rw [←h, hz, mul_zero], by rw [←h, mul_zero]⟩
  obtain ⟨l,_,q⟩ := T.rho_attains n p x y
  obtain ⟨w,a,b⟩ := T.divide_route n p q rfl (mul_pos ht h) (mul_lt_of_lt_one_left h hu)
  exact ⟨w,a,by rw [sub_mul, one_mul, b]⟩

theorem seed_route (hp : Positive T.faces (placement p))
    {l : List (Face T.faces)} {c : ℝ}
    (q : Route (panel T.faces) (T.smooth n p) x y l c)
    (h : c = T.rho n p x y) (hxy : x ≠ y) :
    ∃ z, 0 < T.rho n p x z ∧ T.rho n p x z + T.rho n p z y = T.rho n p x y ∧
      G n (T.coords p x - T.coords p z) = T.rho n p x z := by
  induction q with
  | nil => exact (hxy rfl).elim
  | @step x z y l c f hx hz q ih =>
    have edge : T.rho n p x z = dist (T.smooth n p x) (T.smooth n p z) :=
      T.on_panel n p hx hz
    rw [← edge] at h
    have tail : T.rho n p z y = c := le_antisymm q.bound (by linarith [T.triangle n p x z y])
    by_cases he : x = z
    · subst z
      exact ih tail.symm hxy
    exact ⟨z, lt_of_le_of_ne (T.reaches n p x z).nonneg
      (fun k => he ((T.rho_zero n p hp x z).mp k.symm)), by rwa [tail], edge.symm⟩

end Oct.Motion.Mesh
