import OctGridContact

/-! Separation across an attachment. Distant contacts are controlled
by finite strict slack, the remaining three by one exposed facet each. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



def capPoint (l : ℝ) (i : Grid) : Plane := ⟨l • vector i⟩
def capBlock (l : ℝ) (hl : 0 < l) : Block := ⟨0,l,hl,id,.base⟩
def endFrame (z : Plane) (k : ℝ) (hk : 0 < k) : Block := ⟨z.pt,k,hk,cw,cw_move⟩

theorem tip_start (z : Plane) (hk : 0 < k) :
    framePt (endFrame z k hk) (0,0) = z := by
  apply Plane.ext
  simp [framePt,endFrame,Block.place,Switch.pt,vector,cw]

theorem cap_dist (l : ℝ) (hl : 0 < l) (i j : Grid) :
    dist (capPoint l i) (capPoint l j) = l * N (vector (i-j)) := by
  change N (l • vector i - l • vector j) = _
  rw [difference,← smul_sub,N_smul,abs_of_pos hl]

theorem tip_dist (z : Plane) (hk : 0 < k) (i : Grid) :
    dist z (framePt (endFrame z k hk) i) = k * N (vector i) := by
  rw [dist_comm]
  change N (z.pt+k • cw (vector i)-z.pt) = _
  rw [add_sub_cancel_left,N_smul,abs_of_pos hk,cw_move.norm]

theorem slack (s : Finset Plane) (z : Plane) (l : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, dist x z ≤ l ∨ l+d ≤ dist x z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert w u _ ih =>
    obtain ⟨d,p,q⟩ := ih
    by_cases large : l < dist w z
    · refine ⟨min d (dist w z-l),lt_min p (sub_pos.mpr large),?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl|m
      · right;linarith only [min_le_right d (dist x z-l)]
      exact (q _ m).imp_right fun h => le_trans (add_le_add_right (min_le_left ..) _) h
    refine ⟨d,p,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact .inl (le_of_not_gt large)
    exact q x m

theorem old_clearance (hl : 0 < l) (hk : 0 < k) (hi : rank i ≤ rank j) (diff : i ≠ j)
    (vx : 0 ≤ v.1) (vy : 0 ≤ v.2)
    (split : dist (capPoint l i) (capPoint l j) ≤ l ∨
      l+dist (capPoint l j) (framePt (endFrame (capPoint l j) k hk) v) ≤
        dist (capPoint l i) (capPoint l j)) :
    l ≤ dist (capPoint l i) (framePt (endFrame (capPoint l j) k hk) v) := by
  rcases split with near|far
  · rw [dist_comm,cap_dist l hl] at near
    have sh := le_of_mul_le_mul_left (near.trans_eq (mul_one l).symm) hl
    have h : 0 ≤ rank (j-i) := by
      simp only [rank,Prod.fst_sub,Prod.snd_sub] at hi ⊢
      omega
    have sep := contact_support h (sub_ne_zero.mpr diff.symm) sh vx vy hl.le hk.le
    rw [dist_comm]
    change l ≤ N ((l • vector j + k • cw (vector v)) - l • vector i)
    rw [difference,smul_sub,sub_add_eq_add_sub] at sep
    exact sep
  linarith only [far,dist_triangle_right (capPoint l i) (capPoint l j)
    (framePt (endFrame (capPoint l j) k hk) v)]

theorem tiny_scale (hl : 0 < l) (hd : 0 < D) (U : Finset Grid)
    (origin : (0,0) ∈ U) : ∃ k : ℝ, 0 < k ∧ k ≤ l ∧ k ≤ D ∧ ∀ v ∈ U, k * N (vector v) ≤ D := by
  obtain ⟨i,_,top⟩ := U.exists_max_image (fun v => N (vector v)) ⟨_,origin⟩
  let M := N (vector i)+1
  have hM : 0 < M := by unfold M;linarith [N_nonneg (vector i)]
  refine ⟨min l (D/M),lt_min hl (div_pos hd hM),min_le_left ..,?_,?_⟩
  · apply (min_le_right ..).trans
    rw [div_le_iff₀ hM]
    unfold M
    linarith only [mul_nonneg hd.le (N_nonneg (vector i))]
  intro v hv
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (N_nonneg (vector v))).trans ?_
  have h : N (vector v) ≤ M := (top v hv).trans (by unfold M;linarith)
  exact (mul_le_mul_of_nonneg_left h (div_pos hd hM).le).trans_eq (div_mul_cancel₀ _ hM.ne')

end Oct.GridProof
#print axioms Oct.GridProof.old_clearance
#print axioms Oct.GridProof.tiny_scale
