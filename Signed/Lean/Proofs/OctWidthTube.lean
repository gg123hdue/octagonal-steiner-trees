import OctWidthSpan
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


theorem det_control (hd : Compass d) (v : V) : |det d v| ≤ N v := by
  have e := det_sq d v
  rw [compass_euclid hd,one_mul] at e
  apply le_of_sq_le_sq _ (N_nonneg _)
  rw [sq_abs]
  linarith only [e,sq_nonneg (dot d v),(N_sq_bounds v).1]

theorem strip_measure (hd : Compass d) (x : Plane) (i : ℝ)
    (near : dist y (go x d i) ≤ D) : |det d (y.pt-x.pt)| ≤ D := by
  have eq : det d (y.pt-(go x d i).pt) = det d (y.pt-x.pt) := by
    simp only [det,go,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [← eq]
  exact (det_control hd _).trans near

theorem thin (p : Layout s A P) (qp : Near Q P D) (hd : 0<D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0<l) (mb : b ∈ Q)
    (member : z ∈ part b) (size : b.scale ≤ 64*D)
    (near : dist (go x d k) z ≤ D) (low : 49*D < k) (high : 49*D < l-k) :
    b.scale ≤ 4*r/3 * D := by
  have small := tube_small p qp hd ray nd hl mb member size near low high
  have cd := compass_shot ray nd hl
  have hit (y : Plane) (hy : y ∈ b.sites) : |det d (y.pt-x.pt)| ≤ D := by
    obtain ⟨v,hv,close⟩ := qp _ (ink_cloud.mpr ⟨b,mb,sites_part b hy⟩)
    have short := part_diam member (sites_part b hy)
    have far : dist (go x d k) v ≤ 26*D := by
      linarith only [dist_triangle (go x d k) z v,dist_triangle z y v,near,short,small,close]
    obtain ⟨j,_,_,rfl⟩ := inside_ray
      (interior p ray nd hl (by linarith : 0≤k) (by linarith) hv (by linarith) (by linarith)) hl
    exact strip_measure cd _ _ close
  obtain ⟨y,my,w,mw,sep⟩ := block_span b cd
  have h1 := abs_le.mp (hit y my)
  have h2 := abs_le.mp (hit w mw)
  have e : det d (y.pt-w.pt) = det d (y.pt-x.pt) - det d (w.pt-x.pt) := by
    simp only [det,Prod.fst_sub,Prod.snd_sub];ring
  rw [e] at sep
  have key : b.scale*(3*r/4) ≤ 2*D := sep.trans (abs_le.mpr (by constructor <;> linarith only [h1,h2]))
  have hr : 0<r := by linarith [r_lo]
  have h3 := mul_le_mul_of_nonneg_left key hr.le
  linarith only [h3,congrArg (fun a : ℝ => b.scale*a) r_sq]

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.thin
