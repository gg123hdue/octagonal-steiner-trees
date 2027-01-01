import OctNarrowMatch

/-! A sharper bound on the distance from an arbitrary point of a block
to its nearest marked tip handles scales below the large-frame threshold. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.Narrow
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity Oct.NearBlocks
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}

theorem short_cross (v : Frame a x d f g k) (hi : 0 ≤ i)
    (low : 2*i ≤ long a.scale) :
    dist (go x f i) (go x g k) ≤ 13/20*a.scale := by
  rw [Plane.dist_def]
  simp only [go,add_sub_add_left_eq_sub]
  have geom : sqLen (i • f-k • g) = i^2*sqLen f+k^2*sqLen g-2*i*k*dot f g := by
    simp only [sqLen,dot,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hi0 : i ≤ 31/100*a.scale := by
    unfold long at low;nlinarith only [low,r_hi,a.pos]
  have key := (N_sq_bounds (i • f-k • g)).2
  rw [geom,v.geom.ortho] at key
  apply le_of_sq_le_sq _ (by linarith [a.pos])
  have t0 := mul_le_mul_of_nonneg_left (unit_sq_bounds v.geom.nf).2 (sq_nonneg i)
  have t1 := mul_le_mul_of_nonneg_left (unit_sq_bounds v.geom.ng).2 (sq_nonneg k)
  have t2 := pow_le_pow_left₀ hi hi0 2
  have t3 := pow_le_pow_left₀ v.pos.le v.low.2 2
  linarith only [key,t0,t1,t2,t3,sq_nonneg a.scale]

theorem short_rail (v : Frame a x d f g k) (hi : 0 ≤ i)
    (end' : i ≤ long a.scale) : ∃ u ∈ a.sites, dist (go x f i) u ≤ 13/20*a.scale := by
  rcases le_total (2*i) (long a.scale) with u|u
  · exact ⟨_,v.tip.mark,short_cross v hi u⟩
  obtain ⟨_,_,_,v'⟩ := v.beyond
  refine ⟨_,v'.tip.mark,?_⟩
  rw [← go_rev x f (long a.scale) i]
  exact short_cross v' (by linarith) (by linarith)

theorem short_site (hw : w ∈ part a) : ∃ u ∈ a.sites, dist w u ≤ 13/20*a.scale := by
  obtain ⟨x,d,f,g,k,v,hit⟩ := part_frame hw
  have fixed {u : Plane} (short : k = a.scale/4) (base : dist u x ≤ a.scale/4) :
      ∃ z ∈ a.sites, dist u z ≤ 13/20*a.scale := by
    exact ⟨_,v.tip.mark,by linarith [dist_triangle u x (go x g k),go_dist x v.geom.ng v.pos.le,dist_comm x (go x g k),v.low.2]⟩
  rcases hit with j|j|j
  · obtain ⟨i,hi,le,rfl⟩ := inside_ray j (half_pos a.pos)
    rcases v.kind with ⟨_,mark⟩|⟨inner,joint⟩
    · refine ⟨_,mark,?_⟩
      rw [go_gap x v.geom.nd,abs_of_nonpos (by linarith)];linarith [a.pos]
    rcases le_total i (a.scale/4) with h|h
    · exact fixed (u:=go x d i) inner (by rw [go_dist x v.geom.nd hi];exact h)
    obtain ⟨d',f',g',k',v'⟩ := joint.frame
    have short : k'=a.scale/4 := by
      rcases v'.kind with ⟨_,mark⟩|⟨small,_⟩
      · rcases v'.cover _ (Or.symm v.axis) with e|e|e
        · exact (v.point.free (e.symm ▸ mark)).elim
        · have tr := go_dist x v.geom.nd (half_pos a.pos).le
          have t := go_dist (go x d (a.scale/2)) v'.geom.nf (long_pos a.pos).le
          rw [← e,dist_comm] at t
          linarith [half_lt a.pos]
        exact (v.point.free (e.symm ▸ v'.tip.mark)).elim
      exact small
    refine ⟨_,v'.tip.mark,?_⟩
    have tr := dist_triangle (go x d i) (go x d (a.scale/2)) (go (go x d (a.scale/2)) g' k')
    rw [go_gap x v.geom.nd,abs_of_nonpos (by linarith),dist_comm (go x d (a.scale/2)),go_dist _ v'.geom.ng v'.pos.le] at tr
    linarith only [tr,h,short,a.pos]
  · obtain ⟨i,hi,le,rfl⟩ := inside_ray j (long_pos a.pos)
    exact short_rail v hi le
  obtain ⟨i,hi,le,rfl⟩ := inside_ray j v.pos
  refine ⟨_,v.tip.mark,?_⟩
  rw [go_gap x v.geom.ng,abs_of_nonpos (by linarith)]
  linarith [v.low.2,a.pos]

theorem rod_tip {m : ℝ} (p : Layout s A P) (mb : b ∈ P) (hz : z ∈ s)
    (h : hub b y) (e : Link b y (go y d m)) (nd : N d=1)
    (hl : 0 < l) (hm : 0 < m) (base : dist x y ≤ 8*D)
    (span : |l-m| ≤ 34*D) (big : 344*D < b.scale) (hs : 0 ≤ D)
    (hit : w ∈ Plane.chords.join x (go x d l)) (near : dist w z ≤ D) :
    go y d m ∈ b.sites ∧ dist (go x d l) z ≤ 128*D := by
  obtain ⟨i,hi,le,rfl⟩ := inside_ray hit hl
  have tiny : |i-min i m| ≤ 34*D := by
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    rcases le_total i m with h'|h'
    · rw [min_eq_left h'];linarith
    rw [min_eq_right h'];linarith only [le,(abs_le.mp span).2]
  have move (j n : ℝ) (hn : |j-n| ≤ 34*D) : dist (go x d j) (go y d n) ≤ 42*D := by
    linarith only [go_gap x nd j n,shift_dist x y d n,
      dist_triangle (go x d j) (go x d n) (go y d n),hn,base]
  have bound : dist (go y d (min i m)) z ≤ 43*D := by
    linarith only [move _ _ tiny,near,dist_triangle_left (go y d (min i m)) z (go x d i)]
  obtain ⟨mark,last⟩ := near_site p mb h hz e nd hm (le_min hi hm.le) (min_le_right _ _) bound (by linarith)
  exact ⟨mark,by linarith only [move _ _ span,last,dist_triangle (go x d l) (go y d m) z]⟩

theorem rod_part (q : Layout t B Q) (h : RodSurvey P Q D S) (back : RodSurvey Q P D S)
    (p : Layout s A P) (hd : 0<D) (ds : 38*D≤S) (pq : Near P Q D) (qp : Near Q P D)
    (ma : a ∈ P) (big : 321*S < a.scale)
    (hw : w ∈ part a) (hz : z ∈ t) (close : dist w z ≤ D) :
    ∃ z' ∈ a.sites, dist z' z ≤ 128*D := by
  obtain ⟨x,d,f,g,k,v,hit⟩ := part_frame hw
  obtain ⟨y,base,b,mb,m,v',span,tip,flags⟩ := rod_frame p q hd ds pq qp h back ma v big
  have hs := hd.le
  have wide : 344*D < b.scale := by linarith only [hd,ds,big,(abs_le.mp span).2]
  have exp : |a.scale-b.scale| ≤ 34*D := by linarith
  have start : dist x y ≤ 8*D := by linarith
  rcases hit with onD|onF|onG
  · have small : |a.scale/2-b.scale/2| ≤ 34*D := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp span).1,(abs_le.mp span).2]
    obtain ⟨j,j'⟩ := rod_tip q mb hz v'.point v'.axis v.geom.nd
      (half_pos a.pos) (half_pos b.pos) start small wide hs onD close
    exact ⟨_,flags.mpr j,j'⟩
  · obtain ⟨j,_⟩ := rod_tip q mb hz v'.point v'.rail v.geom.nf
      (long_pos a.pos) (long_pos b.pos) start (by rw [long,long,← sub_mul,abs_mul,abs_of_nonneg (by linarith [r_lo] : (0:ℝ) ≤ (1+r)/4)]; exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [r_hi])).trans exp) wide hs onF close
    exact ((v'.rail_hub mb).not_site q (q.tree.cover.member mb j)).elim
  obtain ⟨_,j⟩ := rod_tip q mb hz v'.point (.inr v'.arm) v.geom.ng
    v.pos v'.pos start (by linarith only [hs,tip]) wide hs onG close
  exact ⟨_,v.tip.mark,j⟩


end Oct.Narrow
#print axioms Oct.Narrow.rod_part


