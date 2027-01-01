import OctProximityOuter

/-! Recover the two ordinary lengths and exclude a change of junction type. -/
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

open Oct.Model
theorem outer_reach (m : Frame a x d f g k) :
    k = a.scale/2 ∨ ∃ e v, Frame a (go x f (long a.scale)) e (-f) v (a.scale/2) := by
  have j := m.point
  have transfer {d' f' g' : V} {k' : ℝ} (p : Frame a x d' f' g' k') : f=f' := by
    rcases p.cover _ m.rail with q|q|q
    · exact False.elim ((half_lt a.pos).ne' (go_unique m.geom.nf p.geom.nd (long_pos a.pos) (half_pos a.pos) q).2)
    · exact (go_unique m.geom.nf p.geom.nf (long_pos a.pos) (long_pos a.pos) q).1
    exact False.elim ((p.low.2.trans_lt (half_lt a.pos)).ne'
      (go_unique m.geom.nf p.geom.ng (long_pos a.pos) p.pos q).2)
  have early {d' f' g' : V} (v : Frame a x d' f' g' (a.scale/2)) : k=a.scale/2 := by
    rcases v.cover _ (show Link a x (go x g k) from .inr m.arm) with z|z|z
    · exact (go_unique m.geom.ng v.geom.nd m.pos (half_pos a.pos) z).2
    · exact False.elim ((m.low.2.trans_lt (half_lt a.pos)).ne (go_unique m.geom.ng v.geom.nf m.pos (long_pos a.pos) z).2)
    exact (go_unique m.geom.ng v.geom.ng m.pos (half_pos a.pos) z).2
  rcases j with rfl|rfl|rfl|rfl
  · exact .inl (early (view0 a))
  · right;rw [transfer (view1 a)]
    have key := direction a J₁ J₀ (-(-u,u)) ((1+r)/4)
      (by ext <;> simp [J₀,J₁,Model.w,u] <;> nlinarith only [r_sq])
    rw [long,key,← a.symmetry.neg,neg_neg]
    exact ⟨_,_,view0 a⟩
  · right;rw [transfer (view2 a)]
    have key := direction a J₂ J₃ (-u,u) ((1+r)/4)
      (by ext <;> simp [J₀,J₁,J₂,J₃,Model.w,u] <;> nlinarith only [r_sq])
    rw [long,key,← a.symmetry.neg]
    exact ⟨_,_,view3 a⟩
  exact .inl (early (view3 a))

theorem at_outside (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Safe P D) (lq : Safe Q D)
    (ma : a ∈ P) (j : Frame a x d f g k) :
    ∃ y, dist x y ≤ 128*D ∧ ∃ b ∈ Q, ∃ m, Frame b y d f g m := by
  obtain ⟨y,base,b,mb,m,w⟩ := match_hub p q ma j pq qp (lp a ma) lq hd
  rcases w with w|w
  · exact ⟨_,base,_,mb,m,w⟩
  exfalso
  obtain ⟨v,n,e⟩ := (outer_reach j).resolve_left (Ne.symm (outer_aligned p q hd pq qp lp lq ma mb j w base))
  obtain ⟨z,near,c,mc,i,h⟩ := match_hub p q ma e pq qp (lp a ma) lq hd
  rcases h with h|h
  · have clip := edge_barrier q hd (h.railShot mc) e.geom.nf (by rw [dist_comm];exact near)
      (show 256*D < long a.scale by linarith [lp a ma,half_lt a.pos])
      ⟨_,⟨_,mb,w.point⟩,by rw [go_back];exact base⟩
    have reach := (h.railShot mc).flip
    let far := go z (-f) (long c.scale)
    have nearby : dist y far ≤ 512*D := by
      have cost := edge_barrier p hd (e.railShot ma) e.geom.nf near
        (show 256*D < long c.scale by linarith [lq c mc,half_lt c.pos])
        (close_hub (h.rail_hub mc) q p qp pq (lq.large hd) (lp.large hd) hd)
      have approx : dist y (go z (-f) (long a.scale)) ≤ 256*D := by
        have r := shift_dist (go x f (long a.scale)) z (-f) (long a.scale)
        rw [go_back] at r
        linarith [dist_triangle y x (go z (-f) (long a.scale)),dist_comm x y]
      have estimate : |long a.scale-long c.scale| ≤ 256*D := by rw [abs_le];constructor <;> linarith
      unfold far
      linarith [go_gap z e.geom.nf (long a.scale) (long c.scale),
        dist_triangle y (go z (-f) (long a.scale)) (go z (-f) (long c.scale))]
    have actual : far=y := by
      by_contra ne
      have lower := node_bound q mb w (h.rail_hub mc).vertex (Ne.symm ne)
      linarith [lq b mb]
    change Shot Q far (- -f) _ at reach
    rw [actual,neg_neg] at reach
    have hit := (w.tipShot mb).unique q reach j.geom.nf w.pos (long_pos c.pos)
    have z0 : go y f (long c.scale) = z := by
      rw [← actual];unfold far;simpa using go_back z (-f) (long c.scale)
    have invalid : Hub Q (go y f m) := by rw [hit,z0];exact ⟨_,mc,h.point⟩
    exact invalid.not_site q (q.tree.cover.member mb w.tip.mark)
  exact (outer_aligned p q hd pq qp lp lq ma mc e h near) rfl

end Oct.Proximity
#print axioms Oct.Proximity.at_outside
