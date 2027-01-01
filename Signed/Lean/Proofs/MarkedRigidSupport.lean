import OctLatticeMatching

/-! A supporting line for every terminal of every rigid six-site network.
The two middle terminals need not be exposed. Both sides of the strip strictly
separate all junctions, which is the strictness needed along the interior arms. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Oct.Marked
open Oct.Lattice Oct.Lattice.Assembly.Skeleton Oct.Model Oct.Bridge.Rooted

private def height6 : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := 3*v.1+(1+r)*v.2
  map_add' x y := by simp; ring
  map_smul' t v := by simp; ring

private theorem ends6 {i : Fin 10} (h : Tip i) :
    height6 (At i) = 0 ∨ height6 (At i) = 1+3*r/2 := by
  have hc : height6 c = 0 := by simp [height6,c]; ring
  have hb : height6 b = 1+3*r/2 := by
    simp [height6,b]
    linarith only [r_sq]
  simp [Tip,ends] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [At,site,p₀,p₁,p₂,p₃,p₄,p₅,hc,hb]

private theorem inner6 {i : Fin 10} (h : ¬ Tip i) :
    0 < height6 (At i) ∧ height6 (At i) < 1+3*r/2 := by
  have hj : i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by
    fin_cases i <;> simp [Tip,ends] at h ⊢
  rcases hj with rfl|rfl|rfl|rfl <;>
    simp [height6,At,site,J₀,J₁,J₂,J₃,w] <;>
    constructor <;> linarith only [r_lo,r_hi,r_sq]

theorem rigid_support {M J : Type} [Fintype M] [Fintype J] {A : Topology M J}
    {P : Node M J → ℝ × ℝ} (h : Rigid A P) (z : Option M) :
    ∃ H : (ℝ × ℝ) →ₗ[ℝ] ℝ, (∀ j, 0 < H (P (joint j) - P (leaf z))) ∧
        ∀ i, 0 ≤ H (P (leaf i) - P (leaf z)) := by
  obtain ⟨a,F,m,s⟩ := h
  obtain ⟨q⟩ := labeling s
  let K : (ℝ × ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun v => height6 (F v)
    map_add' := by intro x y; rw [m.add_eq,map_add]
    map_smul' := by intro t x; rw [m.scalar,map_smul]; rfl }
  have hk (x : Node M J) : K (P x - P (leaf z)) =
      height6 (At (q.index x)) - height6 (At (q.index (leaf z))) := by
    change height6 (F _) = _
    rw [q.point,q.point,m.sub,←map_sub,add_sub_add_left_eq_sub]
  have t (i : Option M) := @ends6 (q.index (leaf i)) ((q.tip _).mpr
    (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  have j (u : J) := @inner6 (q.index (joint u)) (by
    intro hu
    obtain ⟨i,_,e⟩ := List.mem_map.mp ((q.tip _).mp hu)
    cases i <;> cases e)
  rcases t z with lo|hi
  · refine ⟨K,fun u => ?_,fun i => ?_⟩
    · rw [hk,lo,sub_zero]
      exact (j u).1
    rw [hk,lo,sub_zero]
    rcases t i with e|e <;> linarith only [e,r_lo]
  refine ⟨-K,fun u => ?_,fun i => ?_⟩
  · rw [LinearMap.neg_apply,hk,hi,neg_sub]
    exact sub_pos.mpr (j u).2
  rw [LinearMap.neg_apply,hk,hi,neg_sub]
  rcases t i with e|e <;> linarith only [e,r_lo]

end Oct.Marked
