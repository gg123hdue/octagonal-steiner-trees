import OctWidthRecovery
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


def Slim (b : Block) (d : V) (D : ℝ) : Prop :=
  ∀ y ∈ b.sites, ∀ w ∈ b.sites, |det d (y.pt-w.pt)| ≤ 2*D

theorem slim (p : Layout s A P) (qp : Near Q P D) (hd : 0<D)
    (ray : Shot P x d l) (nd : N d=1) (hl : 0<l) (mb : b ∈ Q)
    (member : z ∈ part b) (size : b.scale ≤ 64*D)
    (near : dist (go x d k) z ≤ D) (low : 49*D < k) (high : 49*D < l-k) :
    Slim b d D := by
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
  intro y my w mw
  have h1 := abs_le.mp (hit y my)
  have h2 := abs_le.mp (hit w mw)
  have e : det d (y.pt-w.pt) = det d (y.pt-x.pt) - det d (w.pt-x.pt) := by
    simp only [det,Prod.fst_sub,Prod.snd_sub];ring
  rw [e]
  exact abs_le.mpr (by constructor <;> linarith only [h1,h2])

theorem slim_span {e : V} {i j : Plane} (sb : Slim b (b.orient e) D)
    (mi : i ∈ Model.six) (mj : j ∈ Model.six) : b.scale * |det e (i.pt-j.pt)| ≤ 2*D := by
  have h := sb _ (site b mi) _ (site b mj)
  simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,← b.symmetry.sub] at h
  rw [show det (b.orient e) (b.scale • b.orient (i.pt-j.pt)) =
      b.scale * det (b.orient e) (b.orient (i.pt-j.pt)) by
        simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring,
      abs_mul,abs_of_pos b.pos,b.symmetry.det_abs] at h
  exact h

theorem wide_or_else (he : Compass d) : d = compass 3 ∨ d = compass 7 ∨
    ∃ i ∈ Model.six, ∃ j ∈ Model.six, 2+u < 7/4*|det d (i.pt-j.pt)| := by
  obtain ⟨i,hi,rfl⟩ := he
  have hr : (1414:ℝ)/1000 < r := by nlinarith [r_sq,r_lo]
  interval_cases i
  · refine .inr (.inr ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c];linarith [r_sq,r_lo,r_hi,hr]
  · refine .inr (.inr ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c];linarith [r_sq,r_lo,r_hi,hr]
  · refine .inr (.inr ⟨p₄,by simp [Model.six],p₁,by simp [Model.six],?_⟩)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c];linarith [r_sq,r_lo,r_hi,hr]
  · exact .inl rfl
  · refine .inr (.inr ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c];linarith [r_sq,r_lo,r_hi,hr]
  · refine .inr (.inr ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c];linarith [r_sq,r_lo,r_hi,hr]
  · refine .inr (.inr ⟨p₄,by simp [Model.six],p₁,by simp [Model.six],?_⟩)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num))
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c];linarith [r_sq,r_lo,r_hi,hr]
  · exact .inr (.inl rfl)

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.wide_or_else
#print axioms Oct.Narrow.Width.slim_span
