import OctProximitySharpAlign

/-! Recover terminal type and locations from the large-star estimate. -/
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

theorem point_bound (nd : N d=1) (hd : 0 < D) (base : dist x y ≤ r*D)
    (lengths : |l-k| ≤ (5/3)*D) : dist (go x d l) (go y d k) ≤ 31/10*D := by
  linarith [go_gap x nd l k,shift_dist x y d k,dist_triangle (go x d l) (go x d k) (go y d k),
    mul_lt_mul_of_pos_right r_hi hd]

theorem axis_same (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (u : Frame b y d f g m)
    (base : dist x y ≤ r*D) (rate : |a.scale-b.scale| ≤ (10/3)*D)
    (mark : go x d (a.scale/2) ∈ a.sites) : go y d (b.scale/2) ∈ b.sites := by
  rcases u.kind with ⟨_,tip⟩|⟨_,j⟩
  · exact tip
  obtain ⟨_,_,_,_,w⟩ := j.frame
  obtain ⟨z,close,c,mc,n,u'⟩ := tripod q p hd qp lq lp mb w
  have active : Hub P z := ⟨_,mc,u'.elim (·.point) (·.point)⟩
  obtain ⟨_,_,_,_,u0⟩ := (show hub c z from u'.elim (·.point) (·.point)).frame
  have neq : z ≠ go x d (a.scale/2) := fun price => active.not_site p (price.symm ▸ p.tree.cover.member ma mark)
  have sep := node_bound p mc u0 (v.axisShot ma).flip.vertex neq
  have near := point_bound v.geom.nd hd base (l:=a.scale/2) (k:=b.scale/2)
    (by rw [abs_le];constructor <;> linarith [abs_le.mp rate])
  linarith [lp _ mc,close.near,dist_comm z (go x d (a.scale/2)),mul_lt_mul_of_pos_right r_hi hd,
    dist_triangle (go x d (a.scale/2)) (go y d (b.scale/2)) z]

theorem tight_fit (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (j : Frame a x d f g k) :
    ∃ y, Projection x y d f g D ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m ∧
      |a.scale-b.scale| ≤ (10/3)*D ∧ |k-m| ≤ (5/3)*D ∧
      (go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites) := by
  obtain ⟨y,base,b,mb,m,w⟩ := precise_fit p q hd pq qp lp lq ma j
  have rate := precise_scale p q hd pq qp lp lq ma mb j w base
  have match' : go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites := by
    exact ⟨axis_same p q hd qp lp lq ma mb j w base.near rate,
      axis_same q p hd pq lq lp mb ma w j (by rw [dist_comm];exact base.near)
        (by rw [abs_sub_comm];exact rate)⟩
  refine ⟨_,base,_,mb,_,w,rate,?_,match'⟩
  have estimate := abs_le.mp rate
  rw [abs_le]
  rcases j.kind with ⟨t1,u1⟩|⟨t1,u1⟩ <;> rcases w.kind with ⟨t2,u2⟩|⟨t2,u2⟩
  · constructor <;> linarith
  · exact (u2.free (match'.mp u1)).elim
  · exact (u1.free (match'.mpr u2)).elim
  constructor <;> linarith

theorem sharp_directed (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    ∀ z ∈ s, ∃ z' ∈ t, dist z z' ≤ 31/10*D := by
  intro z hz
  obtain ⟨a,ma,za⟩ := (p.tree.cover z).mp hz
  obtain ⟨x,edge⟩ := short_set za
  have h := ((edges_at (.inl edge : Link a z x)).resolve_left (fun j => j.free za)).2.2
  obtain ⟨d,f,g,k,j⟩ := h.frame
  obtain ⟨y,base,b,mb,m,w,value,low,high⟩ := tight_fit p q hd pq qp lp lq ma j
  rcases j.cover z (.inr edge) with e|e|e
  · rw [e] at za ⊢
    exact ⟨_,q.tree.cover.member mb (high.mp za),point_bound j.geom.nd hd base.near
      (by rw [abs_le];constructor <;> linarith [abs_le.mp value])⟩
  · rw [e] at hz
    exact ((j.rail_hub ma).not_site p hz).elim
  rw [e]
  exact ⟨_,q.tree.cover.member mb w.tip.mark,point_bound j.geom.ng hd base.near low⟩

theorem sharp_local (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 31/10*D :=
  Metric.hausdorffDist_le_of_mem_dist (by linarith)
    (sharp_directed p q hd pq qp lp lq) (sharp_directed q p hd qp pq lq lp)

theorem sharp_hausdorff (p : Layout s A P) (q : Layout t B Q)
    (lp : Room P (Metric.hausdorffDist (ink P) (ink Q)))
    (lq : Room Q (Metric.hausdorffDist (ink P) (ink Q))) :
    Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ 31/10*Metric.hausdorffDist (ink P) (ink Q) := by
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
  exact sharp_local p q pos
    (reach finite (compact q).1 (compact q).2.1.nonempty rfl)
    (reach (by rw [Metric.hausdorffEDist_comm];exact finite) (compact p).1 (compact p).2.1.nonempty
      Metric.hausdorffDist_comm) lp lq

end Oct.Proximity
#print axioms Oct.Proximity.sharp_directed
#print axioms Oct.Proximity.sharp_local
#print axioms Oct.Proximity.sharp_hausdorff
