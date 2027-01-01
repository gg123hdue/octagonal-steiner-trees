import OctNearTips

/-! A marked ordinary tip exposes three specified contacts. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}

open Model
def probes : List V := [Model.c,-Model.b,Model.c-Model.b]

structure Facing (a : Block) (z x : Plane) (F : V → V) : Prop where
  move : Move F
  site : z ∈ a.sites
  cover : ∀ t ∈ probes, a.Contact z (F t)
  edge : x.pt-z.pt = (a.scale / 2) • F sw ∨ a.Contact z (F (-Model.c))

private theorem site (i : Plane) (hi : i ∈ Model.six) : a.place i ∈ a.sites :=
  mem_image.mpr ⟨_,check_terminals ▸ hi,rfl⟩

private theorem diff (a : Block) (i j : Plane) :
    (a.place j).pt - (a.place i).pt = a.scale • a.orient (j.pt-i.pt) := by
  simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,a.symmetry.sub]

private theorem pair (i j : Plane) (hj : j ∈ Model.six)
    (norm : N w = 1) (eq : j.pt-i.pt = w) : a.Contact (a.place i) (a.orient w) :=
  ⟨(a.symmetry.norm _).trans norm,_,site _ hj,by rw [diff,eq]⟩

private theorem diff_norm : N (Model.c-Model.b) = 1 := by
  change dist p₂ p₁ = 1
  rw [dist_comm,d12]

local macro "positions" : tactic => `(tactic|
  (ext <;> simp [sw,p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,Model.w,Model.b,Model.c,u] <;> ring))

theorem ordinary_info (za : Ordinary a z) (mx : (z,x) ∈ a.rods) :
    ∃ F, Facing a z x F := by
  rcases za with rfl|rfl|rfl|rfl
  · refine ⟨a.orient,a.symmetry,site _ (by simp [Model.six]),?_,.inl ?_⟩
    · intro t hm
      simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl
      · apply pair _ p₃ (by simp [Model.six])
        · exact c_norm
        positions
      · apply pair _ p₀ (by simp [Model.six])
        · rw [N_neg]
          exact b_norm
        positions
      · apply pair _ p₂ (by simp [Model.six])
        · exact diff_norm
        positions
    rw [end_one mx,diff,show J₀.pt-p₁.pt = (1/2 : ℝ) • sw by positions,
      a.symmetry.scalar,← mul_smul,← div_eq_mul_one_div]
  · refine ⟨(fun x => a.orient (-x)),a.symmetry.comp neg_move,site _ (by simp [Model.six]),?_,.inr ?_⟩
    · intro t hm
      simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl
      · apply pair _ p₀ (by simp [Model.six])
        · rw [N_neg]
          exact c_norm
        positions
      · apply pair _ p₃ (by simp [Model.six])
        · rw [N_neg,N_neg]
          exact b_norm
        positions
      · apply pair _ p₁ (by simp [Model.six])
        · rw [N_neg]
          exact diff_norm
        positions
    · apply pair _ p₄ (by simp [Model.six])
      · rw [N_neg,N_neg]
        exact c_norm
      positions
  · refine ⟨a.orient,a.symmetry,site _ (by simp [Model.six]),?_,.inr ?_⟩
    · intro t hm
      simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl
      · apply pair _ p₅ (by simp [Model.six])
        · exact c_norm
        positions
      · apply pair _ p₂ (by simp [Model.six])
        · rw [N_neg]
          exact b_norm
        positions
      · apply pair _ p₄ (by simp [Model.six])
        · exact diff_norm
        positions
    · apply pair _ p₁ (by simp [Model.six])
      · rw [N_neg]
        exact c_norm
      positions
  · refine ⟨(fun x => a.orient (-x)),a.symmetry.comp neg_move,site _ (by simp [Model.six]),?_,.inl ?_⟩
    · intro t hm
      simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl
      · apply pair _ p₂ (by simp [Model.six])
        · rw [N_neg]
          exact c_norm
        positions
      · apply pair _ p₅ (by simp [Model.six])
        · rw [N_neg,N_neg]
          exact b_norm
        positions
      · apply pair _ p₃ (by simp [Model.six])
        · rw [N_neg]
          exact diff_norm
        positions
    rw [end_four mx,diff,show J₃.pt-p₄.pt = (1/2 : ℝ) • (-sw) by positions,
      a.symmetry.scalar,← mul_smul,← div_eq_mul_one_div]

end Oct.Recover
