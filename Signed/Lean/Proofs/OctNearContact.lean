import OctNearPath

/-! Quantitative exclusion by an offending pair of unit contacts. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Oct.Recover
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}

theorem contact_bound (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites) (near : dist z z' < min a.scale b.scale)
    (u : a.Contact z v) (t : b.Contact z' w) :
    max a.scale b.scale ≤ N (a.scale • v - b.scale • w) + dist z z' := by
  obtain ⟨n,x,hx,eq⟩ := u
  obtain ⟨m,y,hy,f⟩ := t
  have nz {p o : Plane} {c : Block} {l : V} (len : N l = 1)
      (g : p.pt - o.pt = c.scale • l) : p ≠ o := by
    intro same
    have k := congrArg N g
    rw [same,sub_self,N_zero,N_smul,abs_of_pos c.pos,len,mul_one] at k
    exact c.pos.ne k
  apply (near_pair h ha hb ne za zb hx hy (nz n eq) (nz m f) near).trans
  rw [Plane.dist_def,Plane.dist_def,← eq,← f]
  simpa only [show (x.pt-z.pt)-(y.pt-z'.pt)+(z.pt-z'.pt) = x.pt-y.pt by abel] using
    (N_add_le ((x.pt-z.pt)-(y.pt-z'.pt)) (z.pt-z'.pt))

private theorem compare_contact (le : e ≤ d) (pos : 0 < e) (n : N v = 1)
    (val : N (v-w) ≤ 15/16) : N (d • v - e • w) ≤ d-e/16 := by
  rw [show d • v - e • w = (d-e) • v + e • (v-w) by rw [sub_smul,smul_sub]; abel]
  apply le_trans (N_add_le _ _)
  rw [N_smul,N_smul,abs_of_nonneg (sub_nonneg.mpr le),abs_of_pos pos,n]
  linarith only [mul_le_mul_of_nonneg_left val pos.le]

theorem contact_apart (h : Incidence s P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    (za : z ∈ a.sites) (zb : z' ∈ b.sites)
    (ca : a.Contact z v) (cb : b.Contact z' w) (val : N (v-w) ≤ 15/16) :
    min a.scale b.scale ≤ 16 * dist z z' := by
  by_cases near : dist z z' < min a.scale b.scale
  · have lw := contact_bound h ha hb ne za zb near ca cb
    rcases le_total a.scale b.scale with k|k
    · rw [max_eq_right k,N_sub_comm] at lw
      rw [N_sub_comm] at val
      rw [min_eq_left k]
      linarith only [lw,compare_contact k a.pos cb.1 val]
    rw [max_eq_left k] at lw
    rw [min_eq_right k]
    linarith only [lw,compare_contact k b.pos ca.1 val]
  linarith only [le_of_not_gt near,dist_nonneg (x:=z) (y:=z')]

end Oct.Recover
