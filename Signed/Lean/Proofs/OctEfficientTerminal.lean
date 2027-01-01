import OctEfficientMatch
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Oct.Narrow.Efficient
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w : Plane} {h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric

open Oct.Narrow.Width
variable {m' i : ℝ} {c : Block} {d' g' : V}

theorem rod_part (q : Layout t B Q) (h : Sampling P Q D S) (back : Sampling Q P D S)
    (p : Layout s A P) (hd : 0<D) (ds : 51*D≤S) (pq : Near P Q D) (qp : Near Q P D)
    (ma : a ∈ P) (big : 23*S < a.scale)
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


theorem rod_terminal (p : Layout s A P) (q : Layout t B Q) (hd : 0 < D) (ds : 51*D ≤ S)
    (pq : Near P Q D) (qp : Near Q P D) (pr : Sampling P Q D S) (qr : Sampling Q P D S)
    (hx : x ∈ s) :
    ∃ y ∈ t, dist x y ≤ 15*S := by
  obtain ⟨w,hw,low⟩ := pq x ((compact p).2.2.1 hx)
  obtain ⟨a,ma,ha⟩ := ink_cloud.mp hw
  by_cases large : 23*S < a.scale
  · obtain ⟨v,hv,e⟩ := rod_part p qr pr q hd ds qp pq ma large ha hx (by rw [dist_comm];exact low)
    exact ⟨v,q.tree.cover.member ma hv,by rw [dist_comm];linarith only [e,hd,ds]⟩
  obtain ⟨v,hv,d⟩ := short_site ha
  exact ⟨v,q.tree.cover.member ma hv,by linarith only [low,ds,large,d,hd,dist_triangle x w v]⟩

end Oct.Narrow.Efficient
#print axioms Oct.Narrow.Efficient.rod_terminal
