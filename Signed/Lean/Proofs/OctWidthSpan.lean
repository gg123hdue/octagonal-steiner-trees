import OctNarrowRecovery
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


theorem pull {F : V → V} (m : Move F) (hd : Compass d) :
    ∃ e, Compass e ∧ F e = d := by
  induction m generalizing d with
  | base => exact ⟨d,hd,rfl⟩
  | rot _ ih =>
    obtain ⟨i,hi,rfl⟩ := hd
    have h : (i+1)%8<8 := by omega
    obtain ⟨e,ce,eq⟩ := ih (d:=compass ((i+1)%8)) ⟨_,h,rfl⟩
    exact ⟨e,ce,by simp only [eq,cw_compass h,
      show ((i+1)%8+7)%8=i by omega]⟩
  | ref _ ih =>
    obtain ⟨i,hi,rfl⟩ := hd
    have h : (14-i)%8<8 := by omega
    obtain ⟨e,ce,eq⟩ := ih (d:=compass ((14-i)%8)) ⟨_,h,rfl⟩
    refine ⟨e,ce,?_⟩
    simp only [eq]
    interval_cases i <;> norm_num [mirror,compass]

theorem extremal (hd : Compass d) :
    ∃ i ∈ Model.six, ∃ j ∈ Model.six, 3*r/4 ≤ |det d (i.pt-j.pt)| := by
  obtain ⟨i,hi,rfl⟩ := hd
  interval_cases i
  · refine ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩
    apply le_trans _ (le_abs_self _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]
  · refine ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩
    apply le_trans _ (le_abs_self _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]
  · refine ⟨p₄,by simp [Model.six],p₁,by simp [Model.six],?_⟩
    apply le_trans _ (le_abs_self _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]
  · refine ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩
    apply le_trans _ (neg_le_abs _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]
  · refine ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩
    apply le_trans _ (neg_le_abs _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]
  · refine ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩
    apply le_trans _ (neg_le_abs _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]
  · refine ⟨p₄,by simp [Model.six],p₁,by simp [Model.six],?_⟩
    apply le_trans _ (neg_le_abs _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]
  · refine ⟨p₅,by simp [Model.six],p₀,by simp [Model.six],?_⟩
    apply le_trans _ (le_abs_self _)
    norm_num [det,compass,u,p₅,p₀,p₁,p₄,Model.b,Model.c]; linarith [r_sq,r_lo,r_hi]

theorem block_span (b : Block) (hd : Compass d) :
    ∃ x ∈ b.sites, ∃ y ∈ b.sites, b.scale*(3*r/4) ≤ |det d (x.pt-y.pt)| := by
  obtain ⟨e,ce,rfl⟩ := pull b.symmetry hd
  obtain ⟨i,mi,j,mj,h⟩ := extremal ce
  refine ⟨_,site b mi,_,site b mj,?_⟩
  simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,← b.symmetry.sub]
  rw [show det (b.orient e) (b.scale • b.orient (i.pt-j.pt)) =
      b.scale * det (b.orient e) (b.orient (i.pt-j.pt)) by
        simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring,
      abs_mul,abs_of_pos b.pos,b.symmetry.det_abs]
  exact mul_le_mul_of_nonneg_left h b.pos.le

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.block_span
