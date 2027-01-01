import OctWidthWalk
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow.Width
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric


variable {M : ℝ}

theorem thin_charge (hd : 0<D) (small : b.scale ≤ 4*r/3 * D) (close : dist x z ≤ D)
    (on : z ∈ part b) : ∃ y ∈ b.sites, dist x y ≤ 223/100*D := by
  obtain ⟨y,my,near⟩ := short_site on
  have hr : r < 1415/1000 := by nlinarith [r_sq,r_lo]
  refine ⟨y,my,?_⟩
  linarith only [dist_triangle x z y,close,near,small,mul_lt_mul_of_pos_right hr hd,hd]

theorem survey (p : Layout s A P) (q : Layout t B Q) (pq : Near P Q D) (qp : Near Q P D)
    (hd : 0<D) (space : 38*D ≤ S) (width : M+11/2*D ≤ S)
    (cluster : BoundedSteps t D M) : RodSurvey P Q D S := by
  intro x d l k ray nd hl lo hi
  by_contra! bad
  have cover (i : ℝ) (start : k ≤ i) (finish : i ≤ k+S-D) :
      ∃ y ∈ t, dist (go x d i) y ≤ 223/100*D := by
    obtain ⟨z,mz,c⟩ := pq _ (on_rail ray hl (by linarith : 0≤ i) (by linarith))
    obtain ⟨b,mb,hit⟩ := ink_cloud.mp mz
    have scale : b.scale ≤ 64*D := by
      by_contra! large
      have span := dist_triangle (go x d k) (go x d i) z
      rw [go_gap x nd,abs_of_nonpos (sub_nonpos.mpr start)] at span
      have bound := dist_triangle_right x (go x d i) z
      rw [dist_comm x (go x d i),go_dist x nd (by linarith : 0 ≤ i)] at bound
      exact (bad b mb large z hit (by linarith only [span,finish,c])).not_ge
        (by linarith only [bound,start,c])
    have cap := thin p qp hd ray nd hl mb hit scale c (by linarith) (by linarith)
    obtain ⟨y,my,cost⟩ := thin_charge hd cap c hit
    exact ⟨_,q.tree.cover.member mb my,cost⟩
  have stop := walk_bound cluster hd nd (by linarith : k<k+S-D) cover
  linarith only [stop,width,hd]

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.survey
