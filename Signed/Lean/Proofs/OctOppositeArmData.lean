import OctOppositeArmModel

/-! The three contacts used for an ordinary arm, in its own frame. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z : Plane}
    {d e : ℝ} {v w : V} {F G : V → V}

open Model
private theorem site (i : Plane) (hi : i ∈ Model.six) : a.place i ∈ a.sites :=
  mem_image.mpr ⟨_,check_terminals ▸ hi,rfl⟩

private theorem diff (a : Block) (i j : Plane) :
    (a.place j).pt - (a.place i).pt = a.scale • a.orient (j.pt-i.pt) := by
  simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,a.symmetry.sub]

private theorem pair (i j : Plane) (hj : j ∈ Model.six)
    (norm : N w = 1) (eq : j.pt-i.pt = w) : a.Contact (a.place i) (a.orient w) :=
  ⟨(a.symmetry.norm _).trans norm,_,site _ hj,by rw [diff,eq]⟩

private theorem nsw : N sw = 1 := by
  simp [N,sw,abs_of_pos u_pos,q,u]
  nlinarith only [r_sq]

private theorem identify (f : Move F) {l : ℝ} (hl : 0 < l)
    (nd : 0 < d) (nv : N v = 1) (h : l • F sw = d • v) :
    F sw = v ∧ d = l := by
  have t := congrArg N h
  rw [N_smul,N_smul,abs_of_pos hl,abs_of_pos nd,f.norm,nsw,nv,mul_one,mul_one] at t
  subst d
  exact ⟨smul_right_injective _ hl.ne' h,rfl⟩

local macro "coord_tip" : tactic => `(tactic|
  (ext <;> simp [sw,p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.w,Model.b,Model.c,u] <;> ring))

theorem tip_data (za : Ordinary a z) (mx : (z,x) ∈ a.rods) (nd : 0 < d)
    (nv : N v = 1) (dx : x.pt-z.pt = d • v) : ∃ F, Data a z v d F := by
  rcases za with rfl|rfl|rfl|rfl
  · rw [end_one mx,diff,show J₀.pt-p₁.pt = (1/2 : ℝ) • sw by coord_tip,
      a.symmetry.scalar,← mul_smul,← div_eq_mul_one_div] at dx
    obtain ⟨dir,len⟩ := identify a.symmetry (by have := a.pos; positivity) nd nv dx
    refine ⟨a.orient,a.symmetry,site _ (by simp [Model.six]),dir,?_,?_,.inl len⟩
    · apply pair _ p₃ (by simp [Model.six])
      · exact c_norm
      coord_tip
    · apply pair _ p₀ (by simp [Model.six])
      · rw [N_neg]
        exact b_norm
      coord_tip
  · rw [mid_two mx,diff,show J₁.pt-p₂.pt = (1/4 : ℝ) • (-sw) by coord_tip,
      a.symmetry.scalar,← mul_smul,← div_eq_mul_one_div] at dx
    obtain ⟨dir,len⟩ := identify (a.symmetry.comp neg_move) (by have := a.pos; positivity) nd nv dx
    refine ⟨(fun x => a.orient (-x)),(a.symmetry.comp neg_move),site _ (by simp [Model.six]),dir,?_,?_,.inr ?_⟩
    · apply pair _ p₀ (by simp [Model.six])
      · rw [N_neg]
        exact c_norm
      coord_tip
    · apply pair _ p₃ (by simp [Model.six])
      · rw [N_neg,N_neg]
        exact b_norm
      coord_tip
    · apply pair _ p₄ (by simp [Model.six])
      · rw [N_neg,N_neg]
        exact c_norm
      coord_tip
  · rw [mid_three mx,diff,show J₂.pt-p₃.pt = (1/4 : ℝ) • sw by coord_tip,
      a.symmetry.scalar,← mul_smul,← div_eq_mul_one_div] at dx
    obtain ⟨dir,len⟩ := identify a.symmetry (by have := a.pos; positivity) nd nv dx
    refine ⟨a.orient,a.symmetry,site _ (by simp [Model.six]),dir,?_,?_,.inr ?_⟩
    · apply pair _ p₅ (by simp [Model.six])
      · exact c_norm
      coord_tip
    · apply pair _ p₂ (by simp [Model.six])
      · rw [N_neg]
        exact b_norm
      coord_tip
    · apply pair _ p₁ (by simp [Model.six])
      · rw [N_neg]
        exact c_norm
      coord_tip
  · rw [end_four mx,diff,show J₃.pt-p₄.pt = (1/2 : ℝ) • (-sw) by coord_tip,
      a.symmetry.scalar,← mul_smul,← div_eq_mul_one_div] at dx
    obtain ⟨dir,len⟩ := identify (a.symmetry.comp neg_move) (by have := a.pos; positivity) nd nv dx
    refine ⟨(fun x => a.orient (-x)),(a.symmetry.comp neg_move),site _ (by simp [Model.six]),dir,?_,?_,.inl len⟩
    · apply pair _ p₂ (by simp [Model.six])
      · rw [N_neg]
        exact c_norm
      coord_tip
    · apply pair _ p₅ (by simp [Model.six])
      · rw [N_neg,N_neg]
        exact b_norm
      coord_tip
end Oct.Recover
