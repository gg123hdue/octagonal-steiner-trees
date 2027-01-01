import OctProximityStraight

/-! Recovery at a single large-frame junction in arbitrary assemblies. -/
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

variable {S D m : ℝ}

theorem matched_axis (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : D≤S)
    (pq : Near P Q D) (_qp : Near Q P D) (survey : Survey Q P D S)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (w : Frame b y d f g m)
    (base : dist x y ≤ 128*S) (big : Giant b S) (cost : |a.scale-b.scale| ≤ 512*S)
    (axis : go x d (a.scale/2) ∈ a.sites) : go y d (b.scale/2) ∈ b.sites := by
  rcases w.kind with ⟨_,tip⟩|⟨_,j⟩
  · exact tip
  obtain ⟨_,_,_,_,beyond⟩ := j.frame
  obtain ⟨z,close,c,mc,large,hc⟩ := find_wide q p mb beyond big survey pq hd ds
  obtain ⟨_,_,_,_,u⟩ := hc.frame
  have neq : z ≠ go x d (a.scale/2) := by
    intro eq
    exact (show Hub P z from ⟨_,mc,hc⟩).not_site p (eq.symm ▸ p.tree.cover.member ma axis)
  have sep := node_bound p mc u (v.axisShot ma).flip.vertex neq
  have price := abs_le.mp cost
  have far : dist (go x d (a.scale/2)) (go y d (b.scale/2)) ≤ 384*S := by
    have d1 := go_gap x v.geom.nd (a.scale/2) (b.scale/2)
    have est : |a.scale/2-b.scale/2| ≤ 256*S := by rw [abs_le];constructor <;> linarith
    linarith [shift_dist x y d (b.scale/2),dist_triangle (go x d (a.scale/2)) (go x d (b.scale/2)) (go y d (b.scale/2))]
  linarith [dist_comm z (go x d (a.scale/2)),dist_triangle (go x d (a.scale/2)) (go y d (b.scale/2)) z]

theorem large_frame (p : Layout s A P) (q : Layout t B Q) (hd : 0<D) (ds : D≤S)
    (pq : Near P Q D) (qp : Near Q P D) (survey : Survey P Q D S) (back : Survey Q P D S)
    (ma : a ∈ P) (v : Frame a x d f g k) (big : 1073741824*S < a.scale) :
    ∃ y, dist x y ≤ 128*S ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m ∧ |a.scale-b.scale| ≤ 512*S ∧
      |k-m| ≤ 256*S ∧ (go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites) := by
  have ga : Giant a S := by unfold Giant;linarith
  obtain ⟨y,base,b,mb,bigB,m,w⟩ := fit_directed p q hd ds pq qp survey ma v ga
  have price := wide_price p q hd ds pq qp ma mb v w (ga.medium (hd.trans_le ds)) bigB base
  have gb : Giant b S := by unfold Giant;linarith [abs_le.mp price]
  have axis : go x d (a.scale/2) ∈ a.sites ↔ go y d (b.scale/2) ∈ b.sites := by
    exact ⟨matched_axis p q hd ds pq qp back ma mb v w base gb price,
      matched_axis q p hd ds qp pq survey mb ma w v (by rw [dist_comm];exact base) ga
        (by rw [abs_sub_comm];exact price)⟩
  refine ⟨_,base,_,mb,_,w,price,?_,axis⟩
  have estimate := abs_le.mp price
  rw [abs_le]
  rcases v.kind with ⟨u,r⟩|⟨u,r⟩ <;> rcases w.kind with ⟨t0,t1⟩|⟨t0,t1⟩
  · constructor <;> linarith
  · exact (t1.free (axis.mp r)).elim
  · exact (r.free (axis.mpr t1)).elim
  constructor <;> linarith

end Oct.Proximity
#print axioms Oct.Proximity.large_frame
