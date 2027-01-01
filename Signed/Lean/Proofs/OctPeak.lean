import OctWinner
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

variable {m j k : ℕ} {R r : ℝ} {D B : Complex (Fin k)}
    {s t : Finset (Label D)} {x y : Fin k → Vec} {o i : Label D}


theorem priced (r0 : RadiusBound m j R k) (a : Minimal m j R k)
    (rR : R ≤ r) (bd : ∀ w ∈ scores (Fin k) m j, w.1 ≤ r)
    (h : Polygon D) (v : Valid D (dev x)) (u : vertices D=univ) (c : s.card ≤ m) :
    alpha * charge D s j x ≤ r * cost D s x := by
  by_contra! lt
  have b := (mul_le_mul_of_nonneg_right rR (nonneg h _ _)).trans_lt lt
  have ct := a.all_marks h v c b
  obtain ⟨w,hw,e⟩ := r0.score a h v u ct b
  have lo := bd _ hw
  rw [e] at lo
  exact (not_le.mpr lt) ((div_le_iff₀ (a.pos h b)).mp lo)

structure Peak (D : Complex (Fin k)) (s : Finset (Label D)) (o : Label D)
    (m j : ℕ) (R : ℝ) (x : Fin k → Vec) : Prop extends Winner D s o m j x where
  strict : R < alpha * charge D s j x
  unit : cost D s x = 1
  slack : ‖x‖ ≤ 1
  positive : Positive D (dev x)

theorem Winner.replace (w : Winner D s o m j x) (g : SameDisk D B (dev x))
    (p : Positive B (dev x)) :
    Winner B (s.image (rename g.boundary.same)) (rename g.boundary.same o) m j x := by
  obtain ⟨h,u,c,ho⟩ := w.nice
  obtain ⟨⟨⟨z,_⟩,b⟩,e⟩ := w.fit
  refine ⟨⟨g.disk,g.boundary.same.symm.trans u,?_,mem_image_of_mem _ ho⟩,
    ⟨⟨⟨z,p.valid g.disk⟩,?_⟩,e⟩,?_⟩
  · exact (card_image_of_injective _ (rename_inj _)).trans c
  · exact (same_cost g s).le.trans b
  · rw [same_charge g]
    exact w.best

theorem RadiusBound.exists_peak (r0 : RadiusBound m j R k) (a : Minimal m j R k) :
    ∃ (D : Complex (Fin k)) (s : Finset (Label D)) (o : Label D) (x : Fin k → Vec),
      Peak D s o m j R x := by
  obtain ⟨D,s,o,x,w,b⟩ := r0.best a
  obtain ⟨h,u,c,ho⟩ := w.nice
  obtain ⟨⟨⟨_,v⟩,c1⟩,e⟩ := w.fit
  change Valid D (dev x) at v
  change cost D s x ≤ 1 at c1
  change x o.val=0 at e
  have Rp := scale_pos a.large
  have b' := (mul_le_of_le_one_right Rp.le c1).trans_lt b
  have ce : cost D s x=1 := by
    have upper := priced r0 a b.le (fun z hz => (w.best z hz).1) h v u c.le
    refine le_antisymm c1 (le_of_not_gt fun lt => ?_)
    exact (not_le.mpr (mul_lt_of_lt_one_right (Rp.trans b) lt)) upper
  have sl : ‖x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [← dist_zero_right, ← e, ← ce]
    exact r0.closed a h v u c b' i (by rw [u];simp) o ho
  obtain ⟨B,g,p,_⟩ := a.replace h v (size_full u) ((bad_unfold a.large).mpr ⟨s,c.le,b'⟩)
  exact ⟨B,_,_,x,⟨w.replace g p,by rw [same_charge g]; exact b,
    (same_cost g _).trans ce,sl,p⟩⟩

theorem Peak.maximum (w : Peak D s o m j R x) :
    ∀ᶠ y in 𝓝 x, Valid D (dev y) → y o.val=0 → cost D s y ≤ 1 →
      alpha * charge D s j y ≤ alpha * charge D s j x ∧
      (alpha * charge D s j y = alpha * charge D s j x → energy y ≤ energy x) := by
  have near : ∀ᶠ y in 𝓝 x, ‖y‖ < 2 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (w.slack.trans_lt (by norm_num)))
  filter_upwards [near] with y n
  intro v e c
  have fit : y ∈ feasible D s o :=
    ⟨⟨⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact n.le),v⟩,c⟩,e⟩
  exact w.best (trial D s j y) (mem_scores.mpr ⟨D,s,o,w.nice,y,fit,rfl⟩)

theorem Peak.sub (w : Peak D s o m j R x) (a : Minimal m j R k)
    (r0 : RadiusBound m j R k) (ht : t.card ≤ m) :
    alpha * charge D t j x ≤ (alpha * charge D s j x) * cost D t x :=
  priced r0 a w.strict.le (fun z hz => (w.best z hz).1) w.nice.1
    (w.positive.valid w.nice.1) w.nice.2.1 ht

theorem Peak.fewer (w : Peak D s o m j R x) (a : Minimal m j R k)
    (ht : t.card < m) (ht' : 2 ≤ t.card) :
    alpha * charge D t j x < (alpha * charge D s j x) * cost D t x :=
  (a.subprice w.nice.1 (w.positive.valid w.nice.1) ht).trans_lt
    (mul_lt_mul_of_pos_right (a.squeeze.trans w.strict) (cost_pos w.nice.1 w.positive ht'))

end Oct.Extremal
