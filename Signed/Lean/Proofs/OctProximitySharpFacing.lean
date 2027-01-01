import OctProximitySharpBarrier
import OctNearAttachment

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

variable {D m : ℝ} {c : Block}

theorem resume_small (q : Layout t B Q) (hd : 0 < D) (pq : Near P Q D) (lq : Room Q D)
    (rod : Shot P x f l) (nd : N f = 1) (base : dist x y ≤ r*D) (hk : 0 < k)
    (room : k+7*D ≤ l) (vy : Vertex Q (go y f k)) :
    ∃ c ∈ Q, ∃ j : ℝ, 0 < j ∧ Link c (go y f k) (go (go y f k) f j) := by
  have up := mul_lt_mul_of_pos_right r_hi hd
  have p : 0 ≤ 7*D := by linarith
  obtain ⟨z,hz,le⟩ := pq _ (on_rail rod (by linarith) (add_nonneg hk.le p) room)
  have n : dist (go (go y f k) f (7*D)) z ≤ 3*D := by
    rw [go_add]
    linarith [dist_triangle (go y f (k+7*D)) (go x f (k+7*D)) z,
      shift_dist y x f (k+7*D),dist_comm x y]
  have near : dist (go y f k) z < 20*D := by
    linarith [go_dist (go y f k) nd p,
      dist_triangle (go y f k) (go (go y f k) f (7*D)) z,
      dist_comm (go y f k) (go (go y f k) f (7*D))]
  obtain ⟨c,mc,w,link,t⟩ := ball_safe q vy lq hz near
  obtain ⟨h,di,nh,eq⟩ := compass_link link
  have pos := (show 0 < c.scale/4 by linarith [c.pos]).trans_le (block_floor link)
  obtain ⟨i,hi,_,z'⟩ := inside_ray (eq ▸ t : z ∈ Plane.chords.join (go y f k)
    (go (go y f k) h (dist (go y f k) w))) pos
  have test : N ((7*D) • f-i • h) < 2*(7*D)/3 := by
    rw [z',Plane.dist_def] at n
    simp only [go,add_sub_add_left_eq_sub] at n
    linarith
  rcases line_sharp (compass_shot rod nd (by linarith)) di (show 0 < 7*D by linarith) test with e1|e1
  · exact ⟨_,mc,_,pos,by rw [← e1] at eq;rw [← eq];exact link⟩
  rw [e1,smul_neg,show -((7*D) • h)-i • h= -((7*D) • h+i • h) by abel,
    ← add_smul,N_neg,N_smul,abs_of_nonneg (by linarith),nh] at test
  linarith


theorem short_facing (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) (mc : c ∈ Q)
    (j : Frame a x d f g k) (w : Frame b y d g f m)
    (base : dist x y ≤ r*D) (far : dist (go x f (long a.scale)) z ≤ r*D) (endHub : hub c z) :
    ∃ b' ∈ Q, ∃ e, 0 < e ∧ (go y f m,go (go y f m) f e) ∈ b'.rods ∧
      go (go y f m) f e = z ∧ m+e ≤ long a.scale + (19/2)*D := by
  obtain ⟨_,_,_,j'⟩ := j.beyond
  have lower := bar q pq hd (w.tipShot mb) j.geom.nf w.pos ma j'.point (lp _ ma)
    (by rw [dist_comm];exact base) (by linarith [lp _ ma,half_lt a.pos])
  obtain ⟨_,_,_,_,v⟩ := endHub.frame
  have neq : z ≠ go y f m := fun eq => (show Hub Q _ from ⟨_,mc,endHub⟩).not_site q
    (eq.symm ▸ q.tree.cover.member mb w.tip.mark)
  have budget := mul_lt_mul_of_pos_right r_hi hd
  have room : m + 13*D ≤ long a.scale := by
    by_contra! small
    have lim : |long a.scale-m| ≤ 13*D := by rw [abs_le];constructor <;> linarith
    have price : dist (go x f (long a.scale)) (go y f m) ≤ (r+13)*D := by
      linarith [go_gap x j.geom.nf (long a.scale) m,shift_dist x y f m,
        dist_triangle (go x f (long a.scale)) (go x f m) (go y f m)]
    linarith [lq c mc,node_bound q mc v (w.tipShot mb).flip.vertex neq,
      dist_triangle z (go x f (long a.scale)) (go y f m),dist_comm z (go x f (long a.scale))]
  obtain ⟨c',mc',e,he,coord⟩ := resume_small q hd pq lq (j.railShot ma) j.geom.nf base w.pos (by linarith)
    (w.tipShot mb).flip.vertex
  have sz := marks q mc' (q.tree.cover.member mb w.tip.mark) coord.here
  obtain ⟨_,arm,hub'⟩ := (edges_at coord).resolve_left (fun t => t.free sz)
  have full : Shot Q (go y f m) f e := ⟨_,mc',coord⟩
  have main := j.railShot ma
  have ext : hub c' (go y f (m+e)) := by rw [← go_add];exact hub'
  have up := bar p qp hd main j.geom.nf (long_pos a.pos) mc' ext (lq _ mc') base
    (by linarith [block_floor coord,go_dist (go y f m) j.geom.nf he.le,
      dist_comm (go y f m) (go (go y f m) f e),w.pos,lq c' mc'])
  have lower' : m+e ≤ long a.scale+(19/2)*D := by
    have test := bar q pq hd full j.geom.nf he ma
      (show hub a (go (go x f m) f (long a.scale-m)) by rw [go_add,add_sub_cancel];exact j'.point)
      (lp _ ma) (by rw [shift_dist,dist_comm];exact base)
      (by linarith [w.pos,lq c' mc'])
    linarith
  have actual : go (go y f m) f e=z := by
    by_contra bad
    have mini := node_bound q mc v full.flip.vertex (Ne.symm bad)
    rw [go_add] at mini
    have span : |long a.scale-(m+e)| ≤ 10*D := by rw [abs_le];constructor <;> linarith
    have bound : dist (go x f (long a.scale)) (go y f (m+e)) ≤ (r+10)*D := by
      linarith [go_gap x j.geom.nf (long a.scale) (m+e),shift_dist x y f (m+e),
        dist_triangle (go x f (long a.scale)) (go x f (m+e)) (go y f (m+e))]
    linarith [lq _ mc,dist_comm z (go x f (long a.scale)),
      dist_triangle z (go x f (long a.scale)) (go y f (m+e))]
  exact ⟨_,mc',_,he,arm,actual,lower'⟩

end Oct.Proximity
#print axioms Oct.Proximity.short_facing
