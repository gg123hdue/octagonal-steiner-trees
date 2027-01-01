import MarkedHomothety

/-! Straight interpolation in the cone coordinates of the lifted triangle. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Bridge.Rooted Oct.Lattice Filter
open scoped Topology

def transversal (t s u v k : ℝ) := ((1-k)*t*s + k*u*v) / ((1-k)*t+k*u)

theorem transversal_bounds {t s u v k : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Ioc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hk : k ∈ Set.Icc (0:ℝ) 1) :
    (1-k)*t+k*u ∈ Set.Ioc (0:ℝ) 1 ∧ transversal t s u v k ∈ Set.Icc (0:ℝ) 1 := by
  have a := sub_nonneg.mpr hk.2
  have l := mul_nonneg a ht.1.le
  have r := mul_nonneg hk.1 hu.1.le
  have den : 0 < (1-k)*t+k*u := by
    rcases hk.1.eq_or_lt with e|e
    · simp [←e,ht.1]
    exact add_pos_of_nonneg_of_pos l (mul_pos e hu.1)
  refine ⟨⟨den,?_⟩,div_nonneg (add_nonneg (mul_nonneg l hs.1) (mul_nonneg r hv.1)) den.le,
    (div_le_one den).mpr (add_le_add (mul_le_of_le_one_right l hs.2) (mul_le_of_le_one_right r hv.2))⟩
  linarith [mul_le_of_le_one_right a ht.2,mul_le_of_le_one_right hk.1 hu.2]

theorem cone_mix {t s u v k : ℝ} (z x y : XY) (den : 0 < (1-k)*t+k*u) :
    cone z x y ((1-k)*t+k*u) (transversal t s u v k) =
      mix k (cone z x y t s) (cone z x y u v) := by
  have h (a b : ℝ) : cone z x y a b = z + a • (x-z) + (a*b) • (y-x) := by
    unfold cone mix;module
  rw [h,h,h,transversal,mul_div_cancel₀ _ den.ne']
  unfold mix
  module

variable {V : Type} [DecidableEq V] [Finite V] {T : Mesh V} {p : V → XY}
  {z : T.Pt} {a b : ℝ → T.Pt} {t r s u v : ℝ} {F : ℝ → ℝ → T.Pt}

set_option maxHeartbeats 500000 in
theorem TriLift.sight (h : TriLift T p z a b r F) (hp : Positive T.faces (Mesh.placement p))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Sight T p (F t s) (F u v) := by
  rcases ht.1.eq_or_lt with e|l
  · rw [←e,show F 0 s = z from (h.leg _ hs).start,←(h.leg _ hv).start]
    exact ⟨_,(h.leg _ hv).sub ⟨le_rfl,zero_le_one⟩ hu⟩
  rcases hu.1.eq_or_lt with e|m
  · rw [←e,show F 0 v = z from (h.leg _ hv).start,←(h.leg _ hs).start]
    exact ⟨_,(h.leg _ hs).sub ht ⟨le_rfl,zero_le_one⟩⟩
  let w := fun k : ℝ => ((1-k)*t+k*u,transversal t s u v k)
  have g := fun k (hk : k ∈ Set.Icc (0:ℝ) 1) =>
    transversal_bounds ⟨l,ht.2⟩ hs ⟨m,hu.2⟩ hv hk
  have maps : Set.MapsTo w (Set.Icc (0:ℝ) 1) Square :=
    fun k hk => ⟨⟨(g k hk).1.1.le,(g k hk).1.2⟩,(g k hk).2⟩
  have c : ContinuousOn w (Set.Icc (0:ℝ) 1) := by
    have den : Continuous (fun k : ℝ => (1-k)*t+k*u) := by fun_prop
    have num : Continuous (fun k : ℝ => (1-k)*t*s+k*u*v) := by fun_prop
    exact den.continuousOn.prodMk (num.continuousOn.div den.continuousOn
      (fun k hk => (g k hk).1.1.ne'))
  refine ⟨fun k => F (w k).1 (w k).2,?_,?_,(h.cont hp).comp c maps,?_⟩
  · simp [w,transversal,mul_div_cancel_left₀ _ l.ne']
  · simp [w,transversal,mul_div_cancel_left₀ _ m.ne']
  intro k hk
  rw [h.coords (maps hk).1 (maps hk).2,h.coords ht hs,h.coords hu hv]
  exact cone_mix _ _ _ (g k hk).1.1

theorem TriLift.isometric (h : TriLift T p z a b r F) (hp : Positive T.faces (Mesh.placement p))
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    T.oct p (F t s) (F u v) = N (T.coords p (F t s) - T.coords p (F u v)) :=
  (h.sight hp ht hs hu hv).choose_spec.exact_cost

end Oct.Marked
