import OctProximityFacing

/-! Quantitative exclusion of a split long edge at the outside junction. -/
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

variable {D m : ℝ} {d' g' : V} {c : Block}

theorem facing_price (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (pq : Near P Q D) (qp : Near Q P D)
    (lp : Safe P D) (lq : Safe Q D) (ma : a ∈ P) (mb : b ∈ Q)
    (j : Frame a x d f g k) (w : Frame b y d g f m)
    (base : dist x y ≤ 128*D) : b.scale ≤ long a.scale + 256*D := by
  obtain ⟨d',g',k',j'⟩ := j.beyond
  obtain ⟨z,near,c,mc,n,matched⟩ := match_hub p q ma j' pq qp (lp a ma) lq hd
  have hz : Hub Q z := ⟨_,mc,matched.elim (·.point) (·.point)⟩
  obtain ⟨c',mc',e,he,arm,equ,upper⟩ := continue_tip p q hd pq qp lp lq ma mb j w base hz near
  have cn := ((edges_at (show Link c' (go y f m) (go (go y f m) f e) from .inl arm)).resolve_left
    (fun u => u.free (marks q mc' (q.tree.cover.member mb w.tip.mark)
      (show Link c' _ _ from .inl arm).here))).2.2
  rw [equ] at arm cn
  have back : go y f m = go z (-f) e := by rw [← equ,go_back]
  have used : Link c' z (go z (-f) e) := by rw [← back];exact .inr arm
  have hit : Ordinary c' (go y f m) := by
    have local_tip {g' f' : V} (u : Frame c z d' f' g' n) :
        Ordinary c' (go y f m) := by
      have adj := used.here
      have same := u.point.unique q mc u.base mc' adj
      subst c'
      rcases u.cover _ used with o|o|o
      · have wrong := (go_unique j'.geom.nf u.geom.nd he (half_pos c.pos) o).1
        exact (j'.geom.df wrong.symm).elim
      · have order : f'= -f := (go_unique j'.geom.nf u.geom.nf he (long_pos c.pos) o).1.symm
        obtain rfl := order
        have edge := u.rail_hub mc
        have eq := (go_unique j'.geom.nf u.geom.nf he (long_pos c.pos) o).2
        rw [← eq,← back] at edge
        exact (edge.not_site q (q.tree.cover.member mb w.tip.mark)).elim
      rw [back,o];exact u.tip
    rcases matched with h|h
    · exact local_tip h
    exact local_tip h
  have bc : b ≠ c' := by
    rintro rfl
    have same := only_tip w.tip.mark (.inl w.arm) (.inl arm)
    have bad := (go_unique (by rw [N_neg,j.geom.nf]) j.geom.nf w.pos he
      ((go_back y f m).trans (same.trans equ.symm))).1
    have gone : f = 0 := by
      simp only [Prod.ext_iff,Prod.fst_neg,Prod.snd_neg] at bad
      ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> linarith
    have n := j.geom.nf;rw [gone,N_zero] at n;linarith
  have test := near_ordinary q.incidence mb mc' bc w.tip hit w.arm arm
    (by rw [dist_self];simpa using lt_min b.pos c'.pos)
  obtain ⟨u,dir,dx,dy⟩ := test.2
  have dx' := congrArg N dx
  have dy' := congrArg N dy
  change dist y (go y f m) = _ at dx'
  change dist z (go y f m) = _ at dy'
  rw [dist_comm,go_dist y j.geom.nf w.pos.le,N_smul,abs_of_pos (half_pos b.pos),dir] at dx'
  rw [← equ,go_dist _ j.geom.nf he.le,N_smul,abs_of_pos (half_pos c'.pos),N_neg,dir] at dy'
  have scales := test.1
  rw [dist_self] at scales
  linarith [abs_le.mp scales]

theorem outer_aligned (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (pq : Near P Q D) (qp : Near Q P D)
    (lp : Safe P D) (lq : Safe Q D) (ma : a ∈ P) (mb : b ∈ Q)
    (j : Frame a x d f g k) (w : Frame b y d g f m)
    (base : dist x y ≤ 128*D) : a.scale/2 ≠ k := by
  have scale := facing_price p q hd pq qp lp lq ma mb j w base
  have test := edge_barrier p hd (j.tipShot ma) j.geom.ng base
    (show 256*D < long b.scale by linarith [lq _ mb,half_lt b.pos])
    (close_hub (w.rail_hub mb) q p qp pq (lq.large hd) (lp.large hd) hd)
  intro price
  have high : long a.scale < 61/100*a.scale := by
    unfold long;nlinarith only [r_hi,a.pos]
  have upper : long b.scale < 61/100*b.scale := by
    unfold long;nlinarith only [r_hi,b.pos]
  linarith [lp _ ma]

end Oct.Proximity
#print axioms Oct.Proximity.facing_price
#print axioms Oct.Proximity.outer_aligned
