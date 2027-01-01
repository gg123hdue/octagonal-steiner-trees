import OctFillLattice
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}


/-- A mark exposed in two distinct compass directions. -/
theorem double_support {i j : ℕ} (ij : i < j) (lt : j < 8) (mz : z ∈ s)
    (hi : ∀ x ∈ s, (spin i x.pt).1 ≤ (spin i z.pt).1)
    (hj : ∀ x ∈ s, (spin j x.pt).1 ≤ (spin j z.pt).1) : Outlet s := by
  obtain ⟨G,mG,inv,_⟩ := (spin_move i).inverse
  obtain ⟨k,ez⟩ := Nat.exists_eq_add_of_le ij.le
  have hk : k < 8 := by omega
  have err (x : Plane) (hx : x∈s) :
      0 ≤ (spin i (z.pt-x.pt)).1 ∧ 0 ≤ (spin k (spin i (z.pt-x.pt))).1 := by
    rw [← spin_sum,add_comm k i,← ez,spin_sub,spin_sub]
    exact ⟨sub_nonneg.mpr (hi _ hx),sub_nonneg.mpr (hj _ hx)⟩
  by_cases eq : k=4
  · subst k
    have flat (x : Plane) (hx : x ∈ s) : (spin i x.pt).1 = (spin i z.pt).1 := by
      obtain ⟨l,r⟩ := err x hx
      rw [spin_four,Prod.fst_neg,spin_sub,Prod.fst_sub] at r
      exact le_antisymm (hi _ hx) (by linarith)
    obtain ⟨w,hw,mw⟩ := s.exists_max_image (fun p => (spin i p.pt).2) ⟨_,mz⟩
    apply wedge hw mG
    intro x hx _ _
    refine ⟨_,inv (w.pt-x.pt),?_,?_⟩
    · rw [spin_sub];exact sub_nonneg.mpr (mw x hx)
    rw [spin_sub,Prod.fst_sub,Prod.snd_sub,flat w hw,flat x hx]
    linarith only [mw x hx]
  by_cases lo : k<4
  · apply wedge mz (mG.comp swap_move)
    intro x hx _ _
    let w := spin i (z.pt-x.pt)
    obtain ⟨h,l⟩ := err x hx
    refine ⟨(w.2,w.1),inv _,h,?_⟩
    change 0 ≤ (spin k w).1 at l
    change 0 ≤ w.1 at h
    have pos : 0 < k := by omega
    interval_cases k
    · have sub : 0 ≤ w.1 + w.2 := nonneg_of_mul_nonneg_right l u_pos
      change -w.1 ≤ w.2
      linarith
    · rw [spin_two] at l;exact le_trans (neg_nonpos.mpr h) l
    change 0 ≤ (cw (spin 2 w)).1 at l
    rw [spin_two] at l
    have l' : 0 ≤ w.2 + -w.1 := nonneg_of_mul_nonneg_right l u_pos
    linarith
  apply wedge mz (mG.comp (flipY_move.comp swap_move))
  intro x hx _ _
  let w := spin i (z.pt-x.pt)
  obtain ⟨h,l⟩ := err x hx
  refine ⟨(-w.2,w.1),?_,h,?_⟩
  · simp only [neg_neg];exact inv _
  change 0 ≤ (spin k w).1 at l
  change 0 ≤ w.1 at h
  have lim : 5 ≤ k := by omega
  interval_cases k
  · rw [show 5=4+1 by rfl,spin_sum,spin_four,Prod.fst_neg] at l
    have l' : w.1+w.2 ≤ 0 := nonpos_of_mul_nonpos_right (neg_nonneg.mp l) u_pos
    linarith
  · rw [show 6=4+2 by rfl,spin_sum,spin_four,spin_two,Prod.fst_neg] at l
    linarith
  rw [spin_seven] at l
  have l' : 0 ≤ w.1-w.2 := nonneg_of_mul_nonneg_right l u_pos
  linarith

def Based (s c : Finset Plane) : Prop :=
  ∀ i : Fin 8, ∃ z ∈ c, z ∈ s ∧ ∀ x ∈ s, (spin i.val x.pt).1 ≤ (spin i.val z.pt).1

theorem narrow {c : Finset Plane} (basis : Based s c) (small : c.card < 8) : Outlet s := by
  choose f keep marks best using basis
  let g : Fin 8 → ↥c := fun i => ⟨f i,keep i⟩
  have fail : ¬Function.Injective g := by
    intro hi
    have wide := Fintype.card_le_of_injective g hi
    rw [Fintype.card_fin,Fintype.card_coe] at wide
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,e,n⟩ := fail
  have eq : f i=f j := congrArg Subtype.val e
  rcases lt_or_gt_of_ne n with l|r
  · exact double_support l j.isLt (marks i) (best i) (eq.symm ▸ best j)
  exact double_support r i.isLt (marks j) (best j) (eq ▸ best i)

end Oct.Fill
#print axioms Oct.Fill.narrow
