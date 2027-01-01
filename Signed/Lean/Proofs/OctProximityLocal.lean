import OctProximityOrient
import OctRecoverTerminals

/-! Uniform local Lipschitz recovery, with no restriction on the number of blocks. -/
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

variable {D m : ℝ}

theorem move_tip (nd : N d = 1) (base : dist x y ≤ 128*D) (price : |l-k| ≤ 256*D) :
    dist (go x d l) (go y d k) ≤ 384*D := by
  linarith [go_gap x nd l k,shift_dist x y d k,dist_triangle (go x d l) (go x d k) (go y d k)]

theorem same_size (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Safe P D) (lq : Safe Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (w : Frame b y d f g m)
    (base : dist x y ≤ 128*D) : |k-m| ≤ 256*D := by
  have rate := abs_le.mp (price_match p q hd pq qp (lp.large hd) (lq.large hd) ma mb v w base)
  rw [abs_le]
  rcases v.kind with ⟨outer,mark⟩|⟨outer,mark⟩ <;> rcases w.kind with ⟨inner,tick⟩|⟨inner,tick⟩
  · constructor <;> linarith
  · exact (tick.free (terminal_axis p q hd pq qp (lp.large hd) (lq.large hd) ma mb v w base mark)).elim
  · exact (mark.free (terminal_axis q p hd qp pq (lq.large hd) (lp.large hd) mb ma w v
      (by rw [dist_comm];exact base) tick)).elim
  constructor <;> linarith

theorem directed (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Safe P D) (lq : Safe Q D) :
    ∀ z ∈ s, ∃ z' ∈ t, dist z z' ≤ 384*D := by
  intro z hz
  obtain ⟨a,ma,za⟩ := (p.tree.cover z).mp hz
  obtain ⟨x,edge⟩ := short_set za
  have h := ((edges_at (.inl edge : Link a z x)).resolve_left (fun j => j.free za)).2.2
  obtain ⟨d,f,g,k,j⟩ := h.frame
  obtain ⟨y,base,b,mb,m,w⟩ := at_outside p q hd pq qp lp lq ma j
  rcases j.cover z (.inr edge) with e|e|e
  · rw [e] at za ⊢
    have near := terminal_axis p q hd pq qp (lp.large hd) (lq.large hd) ma mb j w base za
    refine ⟨_,q.tree.cover.member mb near,move_tip j.geom.nd base ?_⟩
    have rate := abs_le.mp (price_match p q hd pq qp (lp.large hd) (lq.large hd) ma mb j w base)
    rw [abs_le];constructor <;> linarith
  · rw [e] at hz
    exact ((j.rail_hub ma).not_site p hz).elim
  rw [e]
  exact ⟨_,q.tree.cover.member mb w.tip.mark,move_tip j.geom.ng base
    (same_size p q hd pq qp lp lq ma mb j w base)⟩

theorem local_recovery (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Safe P D) (lq : Safe Q D) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 384*D :=
  Metric.hausdorffDist_le_of_mem_dist (by linarith)
    (directed p q hd pq qp lp lq) (directed q p hd qp pq lq lp)

theorem safe_hausdorff (p : Layout s A P) (q : Layout t B Q)
    (lp : Safe P (Metric.hausdorffDist (ink P) (ink Q)))
    (lq : Safe Q (Metric.hausdorffDist (ink P) (ink Q))) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 384*Metric.hausdorffDist (ink P) (ink Q) := by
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
  exact local_recovery p q pos
    (reach finite (compact q).1 (compact q).2.1.nonempty rfl)
    (reach (by rw [Metric.hausdorffEDist_comm];exact finite) (compact p).1 (compact p).2.1.nonempty
      Metric.hausdorffDist_comm) lp lq

end Oct.Proximity
#print axioms Oct.Proximity.directed
#print axioms Oct.Proximity.local_recovery
#print axioms Oct.Proximity.safe_hausdorff
