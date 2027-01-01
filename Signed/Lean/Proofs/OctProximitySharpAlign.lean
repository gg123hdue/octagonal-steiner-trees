import OctProximitySharpSplit

/-! The two ends of a long diagonal have the same compatible orientation.
They determine its length to within twice the transverse error. -/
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

theorem precise_fit (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (j : Frame a x d f g k) :
    ∃ y, Projection x y d f g D ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m := by
  obtain ⟨y,base,b,mb,m,w⟩ := tripod p q hd pq lp lq ma j
  rcases w with w|w
  · exact ⟨_,base,_,mb,m,w⟩
  exfalso
  obtain ⟨v,n,e⟩ := (outer_reach j).resolve_left (sharp_split p q hd pq qp lp lq ma mb j w base.near)
  obtain ⟨z,near,c,mc,i,h⟩ := tripod p q hd pq lp lq ma e
  rcases h with h|h
  · have far := precise_rail p q hd pq qp lp lq ma mc e h near.near
    rw [go_back] at far
    have same : go z (-f) (long c.scale)=y := by
      by_contra bad
      have up := node_bound q mb w (h.rail_hub mc).vertex (Ne.symm bad)
      linarith [lq _ mb,base.near,mul_lt_mul_of_pos_right r_hi hd,
        dist_triangle y x (go z (-f) (long c.scale)),dist_comm x y]
    have moved := (h.railShot mc).flip
    rw [same,neg_neg] at moved
    have err := (w.tipShot mb).unique q moved j.geom.nf w.pos (long_pos c.pos)
    have back : go y f m = z := by rw [err,← same];simpa using go_back z (-f) (long c.scale)
    exact (show Hub Q z from ⟨_,mc,h.point⟩).not_site q (back ▸ q.tree.cover.member mb w.tip.mark)
  exact (sharp_split p q hd pq qp lp lq ma mc e h near.near) rfl

theorem precise_scale (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (v : Frame a x d f g k) (u : Frame b y d f g m)
    (base : Projection x y d f g D) : |a.scale-b.scale| ≤ (10/3)*D := by
  obtain ⟨_,w0,_,e⟩ := v.beyond
  obtain ⟨z,near,c,mc,i,h⟩ := precise_fit p q hd pq qp lp lq ma e
  have eq : z=go y f (long b.scale) := by
    by_contra bad
    have key := precise_rail p q hd pq qp lp lq ma mb v u base.near
    obtain ⟨_,_,_,h'⟩ := u.beyond
    have u1 := node_bound q mb h' (h.axisShot mc).vertex (Ne.symm bad)
    linarith [lq _ mb,mul_lt_mul_of_pos_right r_hi hd,near.near,
      dist_triangle (go y f (long b.scale)) (go x f (long a.scale)) z,dist_comm (go y f (long b.scale)) (go x f (long a.scale))]
  subst z
  have left := (frame_compass ma v (.inr (.inl rfl))).1
  have right := (frame_compass ma e (.inr (.inl rfl))).1
  have cap : |dot f (x.pt-y.pt)| ≤ D :=
    dot_parallel (show Parallel Q x y g D from ⟨.inl ⟨u.geom.ng,_,u.pos,u.tipShot mb⟩,base.short⟩)
      v.geom.ortho left
  let xf := go x f (long a.scale)
  let yf := go y f (long b.scale)
  have tail : |dot (-f) (xf.pt-yf.pt)| ≤ D := by
    obtain ⟨p0,h0⟩ := near.short
    have off := e.geom.ortho
    have data := det_sq (-f) (xf.pt-yf.pt+p0 • w0)
    have r0 : sqLen (-f) = 1 := compass_euclid right
    have r1 : dot (-f) (xf.pt-yf.pt+p0 • w0) = dot (-f) (xf.pt-yf.pt) := by
      rw [dot_add,show dot (-f) (p0 • w0) = p0*dot (-f) w0 by simp [dot];ring,off,mul_zero,add_zero]
    rw [r0,r1,one_mul] at data
    have geom := (N_sq_bounds (xf.pt-yf.pt+p0 • w0)).1
    have cap := sq_nonneg (det (-f) (xf.pt-yf.pt+p0 • w0))
    change N (xf.pt-yf.pt+p0 • w0) ≤ D at h0
    exact (le_of_sq_le_sq (by rw [sq_abs];linarith only [data,geom,cap] :
      |dot (-f) (xf.pt-yf.pt)|^2 ≤ N (xf.pt-yf.pt+p0 • w0)^2) (N_nonneg _)).trans h0
  unfold xf yf at tail
  have eq : dot (-f) ((go x f (long a.scale)).pt-(go y f (long b.scale)).pt) =
      -(dot f (x.pt-y.pt)+(long a.scale-long b.scale)) := by
    have sq := compass_euclid left
    simp only [go,dot,sqLen,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] at sq ⊢
    linear_combination -(long a.scale-long b.scale)*sq
  rw [eq,abs_neg] at tail
  obtain ⟨w1,w2⟩ := abs_le.mp cap
  obtain ⟨p1,p2⟩ := abs_le.mp tail
  have lower : 3/5 < (1+r)/4 := by linarith [r_lo]
  unfold long at p1 p2
  rw [abs_le];constructor
  · by_contra! bad;nlinarith only [bad,lower,p1,w2,hd]
  by_contra! bad;nlinarith only [bad,lower,p2,w1,hd]

end Oct.Proximity
#print axioms Oct.Proximity.precise_fit
#print axioms Oct.Proximity.precise_scale
