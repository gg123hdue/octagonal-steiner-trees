import OctDescent
/-! The second smoothing index runs on a fixed disk. A strict split gap
survives all sufficiently close smooth comparisons, simultaneously for
every label and every division of the remaining terminals. -/
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical


variable {V : Type} [DecidableEq V] {D : Complex V} {s : Finset (Label D)}
  {x : V → Vec}

def cloud (D : Complex V) (s : Finset (Label D)) := s.image (asPoint D)
def smDev (D : Complex V) (x : V → Vec) (n : ℕ) := Rounded.ofPlane n ∘ develop D (dev x)
def smDist (D : Complex V) (x : V → Vec) (n : ℕ) := intrinsic (panel D) (smDev D x n)
def smCost (D : Complex V) (s : Finset (Label D)) (x : V → Vec) (n : ℕ) :=
  steiner (smDist D x n) (cloud D s)

theorem smDev_cont (D : Complex V) (x : V → Vec) (n : ℕ) :
    Continuous (smDev D x n) := by
  have hc : Continuous (Rounded.ofPlane n) := by
    apply LipschitzWith.continuous (K := ⟨kappa n,(kappa_pos n).le⟩)
    exact LipschitzWith.of_dist_le_mul (fun u v => G_le n (u.pt - v.pt))
  exact hc.comp (continuous_develop _ _)

theorem sm_join (h : Polygon D) (x : V → Vec) (n : ℕ) (u v : Point D) :
    Joined (panel D) (smDev D x n) u v :=
  (h.joined (dev x) u v).changeDev _

theorem sm_travel (h : Polygon D) (x : V → Vec) (n : ℕ) : Travel (smDist D x n) :=
  ⟨intrinsic_self _ _,fun _ _ => (sm_join h x n _ _).comm,
    fun _ _ => (sm_join h x n _ _).nonneg,
    fun u v w => (sm_join h x n u v).triangle (sm_join h x n v w)⟩

theorem sm_cont (h : Polygon D) (x : V → Vec) (n : ℕ) :
    Continuous (fun z : Point D × Point D => smDist D x n z.1 z.2) :=
  continuous_intrinsic closed_panel panel_cover (smDev_cont D x n) (sm_join h x n)

theorem sm_bounds (h : Polygon D) (x : V → Vec) (n : ℕ) (u v : Point D) :
    pathDist D (dev x) u v ≤ smDist D x n u v ∧
    smDist D x n u v ≤ kappa n * pathDist D (dev x) u v := by
  constructor
  · have c := (sm_join h x n u v).rescale (develop D (dev x)) zero_lt_one (fun i t => by
      rw [one_mul]
      exact N_le_G n ((develop D (dev x) i).pt - (develop D (dev x) t).pt))
    rw [one_mul] at c
    exact c
  · exact (h.joined (dev x) u v).rescale _ (kappa_pos n) (fun i t =>
      G_le n ((develop D (dev x) i).pt - (develop D (dev x) t).pt))

theorem sm_pos (h : Polygon D) (p : Positive D (dev x)) (n : ℕ)
    {u v : Point D} (e : u ≠ v) : 0 < smDist D x n u v := by
  exact ((h.travel _).nn _ _).lt_of_ne (fun a => e ((h.dist_zero p _ _).mp a.symm)) |>.trans_le
    (sm_bounds h x n u v).1

theorem sm_cost_bounds (h : Polygon D) (s : Finset (Label D)) (x : V → Vec) (n : ℕ) :
    cost D s x ≤ smCost D s x n ∧ smCost D s x n ≤ kappa n * cost D s x := by
  constructor
  · obtain ⟨K,net,eq,_⟩ := network_min (sm_travel h x n) (sm_cont h x n) (cloud D s)
    refine (steiner_le (h.travel _) net).trans ?_
    have l := scaled_weight (d:=smDist D x n) (e:=pathDist D (dev x)) (a:=1)
      K (fun i t => by rw [one_mul]; exact (sm_bounds h x n i t).1)
    rw [one_mul,eq] at l
    exact l
  · obtain ⟨K,net,eq,_⟩ := h.steiner_min (dev x) (cloud D s)
    refine (steiner_le (sm_travel h x n) net).trans ?_
    have l := scaled_weight K (fun i t => (sm_bounds h x n i t).2)
    rw [eq] at l
    exact l

theorem sm_cost_limit (h : Polygon D) (s : Finset (Label D)) (x : V → Vec) :
    Tendsto (smCost D s x) atTop (𝓝 (cost D s x)) := by
  have b : Tendsto (fun n => kappa n * cost D s x) atTop (𝓝 (cost D s x)) := by
    simpa using kappa_one.mul_const (cost D s x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun n => (sm_cost_bounds h s x n).1) (fun n => (sm_cost_bounds h s x n).2)

def Uncut {I X : Type} [DecidableEq I] [DecidableEq X] (d : X → X → ℝ)
    (label : I → X) (s : Finset I) : Prop :=
  ∀ ⦃i : I⦄ ⦃l r : Finset I⦄, Split s i l r →
    steiner d (s.image label) < steiner d (l.image label) + steiner d (r.image label)

theorem sm_clear (h : Polygon D) (clear : Clear D s x) :
    ∀ᶠ n in atTop, Uncut (smDist D x n) (asPoint D) s := by
  suffices ∀ᶠ n in atTop, ∀ i (l r : Finset (Label D)), Split s i l r →
      smCost D s x n < smCost D l x n + smCost D r x n from
    this.mono fun _ e _ _ _ => e _ _ _
  refine eventually_all.mpr fun i => eventually_all.mpr fun l =>
    eventually_all.mpr fun r => ?_
  by_cases d : Split s i l r
  · exact ((sm_cost_limit h s x).eventually_lt
      ((sm_cost_limit h l x).add (sm_cost_limit h r x)) (clear d)).mono fun _ w _ => w
  · exact Eventually.of_forall fun _ c => (d c).elim

end Oct.Extremal
