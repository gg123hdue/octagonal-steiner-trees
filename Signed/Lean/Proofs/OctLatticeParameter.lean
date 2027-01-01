import OctLatticeRigid

/-!
A perpendicular pair forces purity without a parameter range assumption. Nonnegative lengths suffice for uniqueness.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Bridge.Rooted
namespace Skeleton
variable {M J : Type} [Fintype M] [Fintype J] {A : Topology M J}
  {w : Node M J → ℝ × ℝ} {t : ℝ} {l : M ⊕ J → ℝ}

/-- The model's first two nonvertical directions are perpendicular. -/
theorem model_orthogonal : dot (At 1 - At 6) (At 6 - At 7) = 0 := by
  simp [At,site,dot,Model.p₁,Model.J₀,Model.J₁,Model.b,Model.w]
  ring

theorem Match.locate (g : Match A w) {i j : Id} (d : Adj i j) :
    ∃ e : M ⊕ J, w (some e) - w (A.parent e) = At i - At j ∨
      w (some e) - w (A.parent e) = -(At i - At j) := by
  obtain ⟨x,rfl⟩ := g.index.surjective i
  obtain ⟨y,rfl⟩ := g.index.surjective j
  rw [g.point,g.point]
  rcases (g.edge x y).mp d with a|a
  · obtain ⟨e,_,u⟩ := List.mem_map.mp a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    exact ⟨e,.inr (neg_sub _ _).symm⟩
  obtain ⟨e,_,u⟩ := List.mem_map.mp a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
  exact ⟨e,.inl rfl⟩

theorem Match.right_angle (g : Match A w) :
    ∃ e f : M ⊕ J, dot (w (some e) - w (A.parent e))
      (w (some f) - w (A.parent f)) = 0 := by
  obtain ⟨e,h⟩ := g.locate (i:=1) (j:=6) (by decide +kernel)
  obtain ⟨f,k⟩ := g.locate (i:=6) (j:=7) (by decide +kernel)
  have neg (x y : ℝ × ℝ) : dot (-x) y = -dot x y := by simp [dot];ring
  refine ⟨e,f,?_⟩
  rcases h with h|h <;> rcases k with k|k <;>
    simp only [h,k,neg,dot_neg,model_orthogonal,neg_zero]

theorem Match.nonzero (g : Match A w) (e : M ⊕ J) :
    w (some e) - w (A.parent e) ≠ 0 := by
  have m := (g.edge _ _).mpr (Skeleton.edge A e)
  intro bad
  rw [at_inj (show At (g.index (some e)) = At (g.index (A.parent e)) from by
    rw [g.point,g.point,sub_eq_zero.mp bad])] at m
  exact irreflexive _ m

theorem orthogonal (i j : Motion.Colour) (h : dot (Motion.ray t i) (Motion.ray t j) = 0) :
    t = 0 ∨ t = 1 := by
  have diag (k : Motion.Colour) : dot (Motion.ray t k) (Motion.ray t k) ≠ 0 := by
    intro bad
    apply Motion.ray_ne_zero t k
    unfold dot at bad
    apply Prod.ext
    · change (Motion.ray t k).1 = 0
      nlinarith only [bad,sq_nonneg (Motion.ray t k).2]
    change (Motion.ray t k).2 = 0
    nlinarith only [bad,sq_nonneg (Motion.ray t k).1]
  have rev (x y : ℝ × ℝ) : dot x y = dot y x := by simp only [dot];ring
  have a : dot (Motion.ray t 0) (Motion.ray t 1) ≠ 0 := by
    simp [Motion.ray,dot,u_pos.ne']
  have b : dot (Motion.ray t 0) (Motion.ray t 2) = 0 → t = 0 := by
    intro g
    have prod : -t*u = 0 := by simpa [Motion.ray,dot] using g
    exact neg_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right u_pos.ne')
  have c : dot (Motion.ray t 1) (Motion.ray t 2) = 0 → t = 1 := by
    intro g
    have value : dot (Motion.ray t 1) (Motion.ray t 2) = u*(t-1) := by
      simp [Motion.ray,dot]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp (value.symm.trans g)).resolve_left u_pos.ne')
  fin_cases i <;> fin_cases j
  · exact (diag _ h).elim
  · exact (a h).elim
  · exact .inl (b h)
  · rw [rev] at h; exact (a h).elim
  · exact (diag _ h).elim

  · exact .inr (c h)
  · rw [rev] at h; exact .inl (b h)
  · rw [rev] at h; exact .inr (c h)
  exact (diag _ h).elim

end Skeleton

variable {M J : Type} [Fintype M] [Fintype J] {A : Motion.Tree M J}
  {t u : ℝ} {l k : M ⊕ J → ℝ}

theorem rigid_pure (h : Rigid A (A.nodePoint t l)) :
    (t = 0 ∨ t = 1) ∧ ∀ e, l e ≠ 0 := by
  obtain ⟨v,F,hF,d⟩ := h
  obtain ⟨g⟩ := Skeleton.labeling d
  have nz (e : M ⊕ J) : l e ≠ 0 := by
    have a := g.nonzero e
    rw [add_sub_add_left_eq_sub,← hF.sub,A.difference] at a
    intro bad
    apply a
    change F ((A.sgn e * l e) • Motion.ray t (A.colour e)) = 0
    rw [bad,mul_zero,zero_smul,hF.zero_eq]
  refine ⟨?_,nz⟩
  obtain ⟨e,f,m⟩ := g.right_angle
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← hF.sub,← hF.sub,
    Skeleton.moved hF,A.difference,A.difference] at m
  have sc (a b : ℝ) (x y : ℝ × ℝ) : dot (a • x) (b • y) = a*b*dot x y := by
    simp [dot]
    ring
  change dot ((A.sgn e * l e) • Motion.ray t (A.colour e))
    ((A.sgn f * l f) • Motion.ray t (A.colour f)) = 0 at m
  rw [sc] at m

  have nonzero (x) := mul_ne_zero (A.sgn_ne_zero x) (nz x)
  exact Skeleton.orthogonal _ _ ((mul_eq_zero.mp m).resolve_left
    (mul_ne_zero (nonzero e) (nonzero f)))

theorem rigid_unique_nonnegative (a : Rigid A (A.nodePoint t l)) (b : Rigid A (A.nodePoint u k))
    (hl : ∀ e, 0 ≤ l e) (hk : ∀ e, 0 ≤ k e) : t = u ∧ l = k := by
  obtain ⟨p,m⟩ := rigid_pure a
  obtain ⟨q,n⟩ := rigid_pure b
  exact rigid_unique p q a b (fun i => lt_of_le_of_ne (hl i) (m i).symm)
    (fun i => lt_of_le_of_ne (hk i) (n i).symm)

end Assembly

end
end Oct.Lattice
