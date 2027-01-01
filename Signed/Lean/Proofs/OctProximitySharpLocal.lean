import OctProximitySharpCost

/-! Sharp 80D range. The terminal estimate uses no graph isomorphism
or inherited correspondence of marks as input. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Proximity
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}

theorem terminal_step (nd : N d=1) (hd : 0<D) (base : dist x y ≤ r*D)
    (lengths : |l-k| ≤ (5/6)*D) : dist (go x d l) (go y d k) ≤ 3*D := by
  linarith [go_gap x nd l k,shift_dist x y d k,dist_triangle (go x d l) (go x d k) (go y d k),
    mul_lt_mul_of_pos_right r_hi hd]

theorem firm_directed (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    ∀ z ∈ s, ∃ z' ∈ t, dist z z' ≤ 3*D := by
  intro z hz
  obtain ⟨a,ma,za⟩ := (p.tree.cover z).mp hz
  obtain ⟨x,edge⟩ := short_set za
  have h := ((edges_at (.inl edge : Link a z x)).resolve_left (fun j => j.free za)).2.2
  obtain ⟨d,f,g,k,j⟩ := h.frame
  obtain ⟨y,base,b,mb,m,w⟩ := precise_fit p q hd pq qp lp lq ma j
  obtain ⟨low,high⟩ := price_loose p q hd pq qp lp lq ma mb j w base
  rcases j.cover z (.inr edge) with e|e|e
  · rw [e] at za ⊢
    exact ⟨_,q.tree.cover.member mb (high za).1,terminal_step j.geom.nd hd base.near
      (by rw [abs_le];constructor <;> linarith [abs_le.mp (high za).2])⟩
  · rw [e] at hz
    exact ((j.rail_hub ma).not_site p hz).elim
  rw [e]
  exact ⟨_,q.tree.cover.member mb w.tip.mark,terminal_step j.geom.ng hd base.near low⟩

theorem firm_local (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 3*D :=
  Metric.hausdorffDist_le_of_mem_dist (by linarith)
    (firm_directed p q hd pq qp lp lq) (firm_directed q p hd qp pq lq lp)

theorem firm_hausdorff (p : Layout s A P) (q : Layout t B Q)
    (lp : Room P (Metric.hausdorffDist (ink P) (ink Q)))
    (lq : Room Q (Metric.hausdorffDist (ink P) (ink Q))) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 3*Metric.hausdorffDist (ink P) (ink Q) := by
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (compact p).2.1.nonempty (compact q).2.1.nonempty
    (compact p).1.isBounded (compact q).1.isBounded
  let D := Metric.hausdorffDist (ink P) (ink Q)
  have dn : 0 ≤ D := Metric.hausdorffDist_nonneg
  rcases dn.eq_or_lt with z|pos
  · have same := ((compact p).1.isClosed.hausdorffDist_zero_iff_eq (compact q).1.isClosed finite).mp z.symm
    rw [Recover.terminals_eq p q same,Metric.hausdorffDist_self_zero];exact mul_nonneg (by norm_num) dn
  have reach {C E : Set Plane} (ce : Metric.hausdorffEDist C E ≠ ⊤) (co : IsCompact E) (hn : E.Nonempty)
      (eq : D = Metric.hausdorffDist C E) (z : Plane) (h : z ∈ C) : ∃ y ∈ E, dist z y ≤ D := by
    obtain ⟨y,my,e⟩ := co.exists_isMinOn hn ((continuous_const (y:=z)).dist continuous_id).continuousOn
    refine ⟨_,my,?_⟩
    by_contra! hi
    obtain ⟨w,hw,low⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt h (eq ▸ hi) ce
    exact low.not_ge (e hw)
  exact firm_local p q pos
    (reach finite (compact q).1 (compact q).2.1.nonempty rfl)
    (reach (by rw [Metric.hausdorffEDist_comm];exact finite) (compact p).1 (compact p).2.1.nonempty
      Metric.hausdorffDist_comm) lp lq

end Oct.Proximity
#print axioms Oct.Proximity.firm_directed
#print axioms Oct.Proximity.firm_local
#print axioms Oct.Proximity.firm_hausdorff
