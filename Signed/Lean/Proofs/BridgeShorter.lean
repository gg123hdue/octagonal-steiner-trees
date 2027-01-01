import BridgeClassify
/-! A single explicit local shortening excludes two adjacent junctions when one is a cross. The formula covers a neighbouring cross and a neighbouring tripod simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

/-- A joint at the origin with a neighbour at (e,0).
The north branches have lengths a,b. The east neighbour's southeast
tail has length h. With h=0 that tail is instead its zero seam in
a simultaneous cross resolution. The other arms stay fixed. -/
def expense (e a b h δ : ℝ) :=
  let P : V := (δ,δ)
  let Q : V := (e-δ,δ)
  N ((0,a)-P) + N ((e,b)-Q) + N (Q-P) + N P + N ((e+h*u,-h*u)-Q)

theorem expense_eq {e a b h δ : ℝ} (hh : 0≤h) (hd : 0≤δ)
    (he : 2*δ≤e) (ha : 2*δ≤a) (hb : 2*δ≤b) :
    expense e a b h δ = e+a+b+h+(4*r-6)*δ := by
  have left : N ((0,a)-(δ,δ)) = a-δ+q*δ := by
    change max |0-δ| |a-δ| + q*min |0-δ| |a-δ|=_
    rw [zero_sub,abs_neg,abs_of_nonneg hd,abs_of_nonneg (by linarith : 0≤a-δ),
      max_eq_right (by linarith),min_eq_left (by linarith)]
  have right : N ((e,b)-(e-δ,δ)) = b-δ+q*δ := by
    change max |e-(e-δ)| |b-δ|+q*min |e-(e-δ)| |b-δ|=_
    rw [sub_sub_cancel,abs_of_nonneg hd,abs_of_nonneg (by linarith : 0≤b-δ),
      max_eq_right (by linarith),min_eq_left (by linarith)]
  have bridge : N ((e-δ,δ)-(δ,δ)) = e-2*δ := by
    change max |e-δ-δ| |δ-δ|+q*min |e-δ-δ| |δ-δ|=_
    have p : 0≤e-δ-δ := by linarith
    rw [sub_self,abs_zero,abs_of_nonneg p,max_eq_left p,min_eq_right p];ring
  have seam : N (δ,δ) = r*δ := by
    simp only [N,abs_of_nonneg hd,min_self,max_self,q];ring
  have tail : N ((e+h*u,-h*u)-(e-δ,δ)) = h+r*δ := by
    have p := add_nonneg (mul_nonneg hh u_pos.le) hd
    change max |e+h*u-(e-δ)| |-h*u-δ|+q*min |e+h*u-(e-δ)| |-h*u-δ|=_
    rw [show e+h*u-(e-δ)=h*u+δ by ring,show -h*u-δ=-(h*u+δ) by ring,
      abs_neg,abs_of_nonneg p,max_self,min_self]
    unfold q u
    linear_combination h/2*r_sq
  simp only [expense,left,right,bridge,seam,tail]
  unfold q;ring

theorem expense_start {e a b h : ℝ} (hh : 0≤h) (he : 0<e) (ha : 0<a) (hb : 0<b) :
    expense e a b h 0=e+a+b+h := by
  rw [expense_eq hh le_rfl (by linarith) (by linarith) (by linarith)]
  ring

theorem lower_cost {e a b h ε : ℝ}
    (he : 0<e) (ha : 0<a) (hb : 0<b) (hh : 0≤h) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ δ<ε ∧ 2*δ<e ∧ 2*δ<a ∧ 2*δ<b ∧
      expense e a b h δ < expense e a b h 0 := by
  obtain ⟨δ,pos,lim⟩ := exists_between
    (show 0<min ε (min (e/2) (min (a/2) (b/2))) by
      exact lt_min hε (lt_min (by linarith) (lt_min (by linarith) (by linarith))))
  simp only [lt_min_iff] at lim
  have e' : 2*δ<e := by linarith
  have a' : 2*δ<a := by linarith
  have b' : 2*δ<b := by linarith
  refine ⟨δ,pos,lim.1,e',a',b',?_⟩
  rw [expense_start hh he ha hb,expense_eq hh pos.le e'.le a'.le b'.le]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (by linarith [r_hi]) pos)

end Oct.Bridge.Collapse
