import MarkedTips

/-!
A positive linear combination of two outgoing displacements can be
tested even at a boundary centre. Interpolate the two shortened tips
and then interpolate back toward the centre.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Smooth Filter
open scoped Topology
variable {X I : Type} [TopologicalSpace X] {n : ℕ} {S : Surface X I n}
  {m x y u v : X} {r t s : ℝ}

theorem LocalFlat.mix (h : LocalFlat S m r) (a : S.d m u < r/3) (b : S.d m v < r/3)
    (hs : 0 ≤ s) :
    ∃ z, S.d m z < r ∧ (1+s) • armVec S m z = armVec S m v + s • armVec S m u := by
  have f := h.1
  by_cases e : u=v
  · subst v
    exact ⟨u,by linarith,by rw [add_smul,one_smul]⟩
  rcases hs.eq_or_lt with k|k
  · subst s
    exact ⟨v,by linarith,by simp⟩
  let c := 1+s
  have cp : 0 < c := by unfold c;linarith
  have lp : 0 < c⁻¹ := inv_pos.mpr cp
  have up : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by unfold c;linarith)
  obtain ⟨z,i,j⟩ := S.split u v c⁻¹ lp up
  have vec := S.subpoint (h.2 u v (by linarith) (by linarith)) (S.pos e) lp up i j
  have scaled := congrArg (fun w : XY => c • w) vec
  rw [smul_inv_smul₀ cp.ne'] at scaled
  have le : S.d u z ≤ S.d u v := i.trans_le (mul_le_of_le_one_left (S.nonneg _ _) up.le)
  refine ⟨z,?_,?_⟩
  · have p := S.tri u m v
    rw [S.sym u m] at p
    linarith only [S.tri m u z,p,a,b,le]
  · have eq : armVec S m z = S.p z - S.p u + armVec S m u := by
      unfold armVec;abel
    rw [eq,smul_add,show (1+s) • (S.p z-S.p u) = _ from scaled,add_smul,one_smul]
    unfold armVec
    abel

theorem LocalFlat.shift (h : LocalFlat S m r) (a : Tip S m x t r u)
    (b : Tip S m y t r v) (hs : 0 ≤ s) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ w, S.d m w < r ∧
      armVec S m w = t • δ • (armVec S m y + s • armVec S m x) := by
  obtain ⟨z,k,eq⟩ := h.mix a.near b.near hs
  have near : ∀ᶠ δ in 𝓝 (0:ℝ), δ * (1+s) < 1 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const (by simp)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ hd low
  have pd : 0 < δ := low
  obtain ⟨w,f,g⟩ := h.along k (mul_pos pd (by linarith)) hd
  refine ⟨w,f,?_⟩
  rw [g,mul_smul,eq,b.along,a.along,smul_comm s t,← smul_add,smul_comm δ t]

theorem pair_test (h : LocalFlat S m r) (a : Tip S m x t r u) (b : Tip S m y t r v)
    (ht : 0 < t) (test : ∀ w, S.d m x + S.d m y ≤ S.d w x + S.d w y + S.d m w) :
    Select.Two n (armVec S m x) (armVec S m y) := by
  intro s hs
  filter_upwards [h.shift a b hs] with δ k
  obtain ⟨w,hw,eq⟩ := k
  have left := h.reduce a ht hw eq
  have right := h.reduce b ht hw eq
  have bill := test w
  rw [h.return_cost ht hw eq] at bill
  dsimp only
  apply le_of_mul_le_mul_left _ ht
  linarith only [left,right,bill]

end Oct.Marked
