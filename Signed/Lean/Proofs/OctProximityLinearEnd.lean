import OctProximityLinearFrame
import OctNearSharp
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}

theorem cross_terminal (v : Frame a x d f g k) (hi : 0 ≤ i)
    (low : 2*i ≤ long a.scale) :
    dist (go x f i) (go x g k) ≤ 3/4*a.scale := by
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

theorem rail_terminal (v : Frame a x d f g k) (hi : 0 ≤ i)
    (end' : i ≤ long a.scale) : ∃ u ∈ a.sites, dist (go x f i) u ≤ 3/4*a.scale := by
  rcases le_total (2*i) (long a.scale) with u|u
  · exact ⟨_,v.tip.mark,cross_terminal v hi u⟩
  obtain ⟨_,_,_,v'⟩ := v.beyond
  refine ⟨_,v'.tip.mark,?_⟩
  rw [← go_rev x f (long a.scale) i]
  exact cross_terminal v' (by linarith) (by linarith)

theorem close_site (hw : w ∈ part a) : ∃ u ∈ a.sites, dist w u ≤ 3/4*a.scale := by
  obtain ⟨x,d,f,g,k,v,hit⟩ := part_frame hw
  have fixed {u : Plane} (base : dist u x ≤ a.scale/4) :
      ∃ z ∈ a.sites, dist u z ≤ 3/4*a.scale := by
    exact ⟨_,v.tip.mark,by linarith [dist_triangle u x (go x g k),go_dist x v.geom.ng v.pos.le,dist_comm x (go x g k),v.low.2]⟩
  rcases hit with j|j|j
  · obtain ⟨i,hi,le,rfl⟩ := inside_ray j (half_pos a.pos)
    rcases v.kind with ⟨_,mark⟩|⟨_,joint⟩
    · refine ⟨_,mark,?_⟩
      rw [go_gap x v.geom.nd,abs_of_nonpos (by linarith)];linarith [a.pos]
    rcases le_total i (a.scale/4) with h|h
    · exact fixed (u:=go x d i) (by rw [go_dist x v.geom.nd hi];exact h)
    obtain ⟨_,_,g',k',v'⟩ := joint.frame
    refine ⟨_,v'.tip.mark,?_⟩
    have tr := dist_triangle (go x d i) (go x d (a.scale/2)) (go (go x d (a.scale/2)) g' k')
    rw [go_gap x v.geom.nd,abs_of_nonpos (by linarith),dist_comm (go x d (a.scale/2)),go_dist _ v'.geom.ng v'.pos.le] at tr
    linarith [v'.low.2]
  · obtain ⟨i,hi,le,rfl⟩ := inside_ray j (long_pos a.pos)
    exact rail_terminal v hi le
  obtain ⟨i,hi,le,rfl⟩ := inside_ray j v.pos
  refine ⟨_,v.tip.mark,?_⟩
  rw [go_gap x v.geom.ng,abs_of_nonpos (by linarith)]
  linarith [v.low.2,a.pos]

theorem linear_part (q : Layout t B Q) (h : Survey P Q D S) (back : Survey Q P D S)
    (p : Layout s A P) (hd : 0<D) (ds : 256*D≤S) (pq : Near P Q D) (qp : Near Q P D)
    (ma : a ∈ P) (big : 321*S < a.scale)
    (hw : w ∈ part a) (hz : z ∈ t) (close : dist w z ≤ D) :
    ∃ z' ∈ a.sites, dist z' z ≤ 4096*D := by
  obtain ⟨x,d,f,g,k,v,hit⟩ := part_frame hw
  obtain ⟨y,base,b,mb,m,v',span,tip,flags⟩ := survey_frame p q hd ds pq qp h back ma v big
  have hs := hd.le
  have wide : 16384*D < b.scale := by linarith only [hd,ds,big,(abs_le.mp span).2]
  have exp : |a.scale-b.scale| ≤ 512*D := by linarith
  have start : dist x y ≤ 128*D := by linarith
  rcases hit with onD|onF|onG
  · have small : |a.scale/2-b.scale/2| ≤ 512*D := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp span).1,(abs_le.mp span).2]
    obtain ⟨j,j'⟩ := paired_edge q mb hz v'.point v'.axis v.geom.nd
      (half_pos a.pos) (half_pos b.pos) start small wide hs onD close
    exact ⟨_,flags.mpr j,j'⟩
  · obtain ⟨j,_⟩ := paired_edge q mb hz v'.point v'.rail v.geom.nf
      (long_pos a.pos) (long_pos b.pos) start (long_diff exp) wide hs onF close
    exact ((v'.rail_hub mb).not_site q (q.tree.cover.member mb j)).elim
  obtain ⟨_,j⟩ := paired_edge q mb hz v'.point (.inr v'.arm) v.geom.ng
    v.pos v'.pos start (by linarith only [hs,tip]) wide hs onG close
  exact ⟨_,v.tip.mark,j⟩


end Oct.NearBlocks
#print axioms Oct.NearBlocks.linear_part
