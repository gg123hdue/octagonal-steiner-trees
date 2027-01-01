import OctProximityMatch

/-! Tests for matching an internal edge and recovering the common scale. -/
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

theorem vertex_in (v : Vertex P y) : y ∈ ink P := by
  obtain ⟨e,me,r|r⟩ := v
  · exact ⟨_,me,by rw [r];exact Plane.chords.left _ _⟩
  exact ⟨_,me,by rw [r];exact Plane.chords.right _ _⟩

theorem no_inner_node (p : Layout s A P) (m : Shot P x d l) (nd : N d = 1)
    (hl : 0 < l) (hk : 0 ≤ k) (le : k ≤ l) (v : Vertex P y)
    (lo : dist (go x d k) y < k) (hi : dist (go x d k) y < l-k) : False := by
  have mid := interior p m nd hl hk le (vertex_in v) lo hi
  have low : y ≠ x := by intro e;rw [e,go_dist x nd hk] at lo;exact lo.false
  have high : y ≠ go x d l := by
    intro e
    rw [e,go_gap _ nd,abs_of_nonpos (by linarith)] at hi;linarith
  obtain ⟨a,ma,edge⟩ := m
  obtain ⟨e,me,eq,endpt⟩ := edge.member ma
  have pr := v.endpoint p me (eq ▸ mid)
  grind

theorem shift_dist (x y : Plane) (d : V) (m : ℝ) :
    dist (go x d m) (go y d m) = dist x y := by
  rw [gap_go,sub_self,zero_smul,add_zero];rfl

theorem close_hub (h : Hub P y) (p : Layout s A P) (q : Layout t B Q)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Large P D) (lq : Large Q D) (hd : 0 < D) :
    Loc Q y D := by
  obtain ⟨a,ma,v⟩ := h
  obtain ⟨d,f,g,k,j⟩ := v.frame
  exact locate_hub p q ma j (lp _ ma) lq pq qp hd

theorem edge_barrier (p : Layout s A P) (hd : 0 < D)
    (m : Shot P x d l) (nd : N d = 1) (base : dist x y ≤ 128*D)
    (far : 256*D < k) (node : Loc P (go y d k) D) : l ≤ k+256*D := by
  by_contra! bad
  obtain ⟨z,hz,dz⟩ := node
  have close : dist (go x d k) z ≤ 256*D := by
    linarith [dist_triangle (go x d k) (go y d k) z,shift_dist x y d k]
  exact no_inner_node p m nd (by linarith) (by linarith : 0 ≤ k) (by linarith)
    hz.vertex (by linarith) (by linarith)

theorem price_match (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Large P D) (lq : Large Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (w : Frame b y d f g m)
    (base : dist x y ≤ 128*D) : |a.scale-b.scale| ≤ 512*D := by
  have left := edge_barrier p hd (v.railShot ma) v.geom.nf base
    (show 256*D < long b.scale by linarith [half_lt b.pos,lq _ mb])
    (close_hub (w.rail_hub mb) q p qp pq lq lp hd)
  have right := edge_barrier q hd (w.railShot mb) v.geom.nf (by rw [dist_comm];exact base)
    (show 256*D < long a.scale by linarith [half_lt a.pos,lp _ ma])
    (close_hub (v.rail_hub ma) p q pq qp lp lq hd)
  rw [abs_le]
  have h : 1/2 < (1+r)/4 := by linarith [r_lo]
  unfold long at left right
  constructor
  · by_contra! bad;nlinarith only [bad,right,h,hd]
  by_contra! bad;nlinarith only [bad,left,h,hd]

theorem terminal_axis (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Large P D) (lq : Large Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (w : Frame b y d f g m)
    (base : dist x y ≤ 128*D) (axis : go x d (a.scale/2) ∈ a.sites) :
    go y d (b.scale/2) ∈ b.sites := by
  rcases w.kind with ⟨_,tip⟩|⟨_,j⟩
  · exact tip
  obtain ⟨z,hz,close⟩ := close_hub (show Hub Q _ from ⟨_,mb,j⟩) q p qp pq lq lp hd
  obtain ⟨c,mc,hc⟩ := hz
  obtain ⟨_,_,_,_,u⟩ := hc.frame
  have neq : z ≠ go x d (a.scale/2) := by
    intro eq
    exact (show Hub P z from ⟨_,mc,hc⟩).not_site p (eq.symm ▸ p.tree.cover.member ma axis)
  have sep := node_bound p mc u (v.axisShot ma).flip.vertex neq
  have cost := abs_le.mp (price_match p q hd pq qp lp lq ma mb v w base)
  have far : dist (go x d (a.scale/2)) (go y d (b.scale/2)) ≤ 384*D := by
    have d1 := go_gap x v.geom.nd (a.scale/2) (b.scale/2)
    have est : |a.scale/2-b.scale/2| ≤ 256*D := by rw [abs_le];constructor <;> linarith
    linarith [shift_dist x y d (b.scale/2),dist_triangle (go x d (a.scale/2)) (go x d (b.scale/2)) (go y d (b.scale/2))]
  linarith [lp c mc,dist_comm z (go x d (a.scale/2)),dist_triangle (go x d (a.scale/2)) (go y d (b.scale/2)) z]

end Oct.Proximity
#print axioms Oct.Proximity.price_match
#print axioms Oct.Proximity.terminal_axis
