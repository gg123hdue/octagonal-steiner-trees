import OctDirectNeighborMove
import OctTriad

/-! Exhaustion of the eastern neighbour's two outer arms by steep and diagonal cases. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {e a b c d ε : ℝ} {Y Z : V}

private theorem choose_vertical (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (leftY : 0 ≤ Y.1) (steep : Y.1 < Y.2 ∨ Y.1 < -Y.2) (heps : 0 < ε) :
    ∃ A P Q : V, (A = (0,a) ∨ A = (0,-d)) ∧ N P < ε ∧ N Q < ε ∧ Gain e A Y Z P Q := by
  rcases steep with up|down
  · obtain ⟨P,Q,h,k,v⟩ := upper_move Z he ha leftY up heps
    exact ⟨_,P,Q,.inl rfl,h,k,.inl v⟩
  obtain ⟨P,Q,h,k,v⟩ := upper_move (Z.1,-Z.2) he hd leftY down heps
  have g : Gain e (0,d) (Y.1,-Y.2) (Z.1,-Z.2) P Q := .inl v
  have p : Gain e (0,- -d) (Y.1,-Y.2) (Z.1,-Z.2) P Q := by simpa using g
  exact ⟨_,_,_,.inr rfl,(flipY_move.norm _).trans_lt h,(flipY_move.norm _).trans_lt k,Gain.flip (A:=(0,-d)) (Y:=Y) (Z:=Z) p⟩

private theorem slope (n : 0 < N Y) (l : |Y.2| ≤ Y.1) : 0 < Y.1 := by
  by_contra! bad
  have y := abs_eq_zero.mp (le_antisymm (l.trans bad) (abs_nonneg _))
  have x := le_antisymm bad ((abs_nonneg _).trans l)
  exact (N_pos_iff _).mp n (Prod.ext x y)

/-- Two nonzero rays on the right with slopes of magnitude at most one can only
have nonpositive dot product when both saturate opposite sides of the cone. -/
private theorem extremal (n : 0 < N Y) (n' : 0 < N Z)
    (l : |Y.2| ≤ Y.1) (m : |Z.2| ≤ Z.1) (gap : dot Y Z ≤ 0) :
    (Y.2 = Y.1 ∧ Z.2 = -Z.1) ∨ (Z.2 = Z.1 ∧ Y.2 = -Y.1) := by
  have py := slope n l
  have pz := slope n' m
  unfold dot at gap
  have sat : Y.1*Z.1 ≤ |Y.2| * |Z.2| := by rw [← abs_mul];linarith [neg_le_abs (Y.2*Z.2)]
  have same {x y : V} (hx : |x.2| ≤ x.1) (hy : |y.2| ≤ y.1) (pos : 0 < y.1)
      (u : x.1*y.1 ≤ |x.2| * |y.2|) : |x.2| = x.1 := by
    apply le_antisymm hx
    exact le_of_mul_le_mul_right (u.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg _))) pos
  have u := same l m pz sat
  have v := same m l py (by rwa [mul_comm Z.1,mul_comm |Z.2|])
  rcases eq_or_eq_neg_of_abs_eq u with y|y <;> rcases eq_or_eq_neg_of_abs_eq v with z|z
  · rw [y,z] at gap;linarith [mul_pos py pz]
  · exact .inl ⟨y,z⟩
  · exact .inr ⟨z,y⟩
  rw [y,z] at gap;linarith [mul_pos py pz]

/-- The two exterior rays are actual, unnormalized displacements from E. -/
theorem neighbor_move (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (hY : 0 < N Y) (hZ : 0 < N Z) (leftY : 0 ≤ Y.1) (leftZ : 0 ≤ Z.1)
    (gap : dot Y Z ≤ 0) (heps : 0 < ε) :
    ∃ A P Q : V, (A = (0,a) ∨ A = (0,-d)) ∧ N P < ε ∧ N Q < ε ∧ Gain e A Y Z P Q := by
  by_cases high : Y.1 < |Y.2|
  · exact choose_vertical he ha hd leftY (lt_abs.mp high) heps
  by_cases low : Z.1 < |Z.2|
  · obtain ⟨A,P,Q,arm,h,k,g⟩ := choose_vertical (Z:=Y) he ha hd leftZ (lt_abs.mp low) heps
    exact ⟨A,P,Q,arm,h,k,g.swap⟩
  have hy := slope hY (le_of_not_gt high)
  have hz := slope hZ (le_of_not_gt low)
  rcases extremal hY hZ (le_of_not_gt high) (le_of_not_gt low) gap with ⟨y,z⟩|⟨z,y⟩
  · obtain ⟨P,Q,h,k,g⟩ := diagonal_move (e:=e) ha hy hz heps
    have kY : Y = (Y.1,Y.1) := Prod.ext rfl y
    have kZ : Z = (Z.1,-Z.1) := Prod.ext rfl z
    rw [← kY,← kZ] at g
    exact ⟨_,P,Q,.inl rfl,h,k,g⟩
  obtain ⟨P,Q,h,k,g⟩ := diagonal_move (e:=e) ha hz hy heps
  have kY : Y = (Y.1,-Y.1) := Prod.ext rfl y
  have kZ : Z = (Z.1,Z.1) := Prod.ext rfl z
  rw [← kY,← kZ] at g
  exact ⟨_,P,Q,.inl rfl,h,k,g.swap⟩

theorem tripod_move {y z f g h : V} (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (hb : 0 < b) (hc : 0 < c) (star : Select.Tri (-1,0) y z f g h) (heps : 0 < ε) :
    ∃ A P Q : V, (A = (0,a) ∨ A = (0,-d)) ∧ N P < ε ∧ N Q < ε ∧
      Gain e A (b • y) (c • z) P Q := by
  have pair {x y z f g h : V} (t : Select.Tri x y z f g h) : Compatible x y := by
    have eq : f+g = -h := eq_neg_of_add_eq_zero_left t.sum
    exact ⟨_,_,t.fst,t.snd,by rw [eq];exact t.trd.neg.bounded⟩
  have dir {x : V} (c : Compatible (-1,0) x) : 0 ≤ x.1 := by simpa [dot] using c.dot_le
  apply neighbor_move he ha hd _ _ _ _ _ heps
  · rwa [N_smul,abs_of_pos hb,star.snd.unit,mul_one]
  · rwa [N_smul,abs_of_pos hc,star.trd.unit,mul_one]
  · exact mul_nonneg hb.le (dir (pair star))
  · exact mul_nonneg hc.le (dir (pair star.flip))
  have prod : dot (b • y) (c • z) = b*c*dot y z := by simp [dot];ring
  rw [prod]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hb hc).le (pair star.rotate).dot_le

end Oct.Direct

#print axioms Oct.Direct.neighbor_move
#print axioms Oct.Direct.two_cross_move
#print axioms Oct.Direct.tripod_move
