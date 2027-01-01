import OctStrictCross

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice 
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {e a b c d ε : ℝ} {A Y Z P Q : V}

private theorem reflect_delta (H : V → ℝ) (m : ∀ z : V, H (z.1,-z.2) = H z) :
    DeltaCross H e (A.1,-A.2) (Y.1,-Y.2) (Z.1,-Z.2) (P.1,-P.2) (Q.1,-Q.2) =
      DeltaCross H e A Y Z P Q := by
  let T : V → V := fun z => (z.1,-z.2)
  have east : T (e,0) = (e,0) := by simp [T]
  have mv : Move T := flipY_move
  have eq : ∀ z, H (T z) = H z := m
  change DeltaCross H e (T A) (T Y) (T Z) (T P) (T Q) = _
  unfold DeltaCross
  have line : (e,0) + T Q - T P = T ((e,0)+Q-P) := by rw [mv.sub,mv.add_eq,east]
  rw [← mv.sub,← mv.sub Y,← mv.sub Z,line]
  simp only [eq]

private theorem choose_vertical (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (leftY : 0 ≤ Y.1) (steep : Y.1 < Y.2 ∨ Y.1 < -Y.2) (heps : 0 < ε) :
    ∃ A P Q : V, (A = (0,a) ∨ A = (0,-d)) ∧ N P < ε ∧ N Q < ε ∧ Win e A Y Z P Q := by
  rcases steep with up|down
  · obtain ⟨P,Q,h,k,v⟩ := upper_move Z he ha leftY up heps
    exact ⟨_,P,Q,.inl rfl,h,k,.inl v⟩
  obtain ⟨P,Q,h,k,v⟩ := upper_move (Z.1,-Z.2) he hd leftY down heps
  have p : DeltaCross N e (0,- -d) (Y.1,-Y.2) (Z.1,-Z.2) P Q < 0 := by simpa using v
  refine ⟨_,_,_,.inr rfl,(flipY_move.norm _).trans_lt h,(flipY_move.norm _).trans_lt k,.inl ?_⟩
  have eq := reflect_delta (e:=e) (A:=((0,- -d) : V)) (Y:=(Y.1,-Y.2)) (Z:=(Z.1,-Z.2))
    (P:=P) (Q:=Q) N flipY_move.norm
  simp only [neg_neg] at eq p
  rw [eq]
  exact p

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
theorem strong_neighbor (he : 0 < e) (ha : 0 < a) (hd : 0 < d)
    (hY : 0 < N Y) (hZ : 0 < N Z) (leftY : 0 ≤ Y.1) (leftZ : 0 ≤ Z.1)
    (gap : dot Y Z ≤ 0) (heps : 0 < ε) :
    ∃ A P Q : V, (A = (0,a) ∨ A = (0,-d)) ∧ N P < ε ∧ N Q < ε ∧ Win e A Y Z P Q := by
  by_cases high : Y.1 < |Y.2|
  · exact choose_vertical he ha hd leftY (lt_abs.mp high) heps
  by_cases low : Z.1 < |Z.2|
  · obtain ⟨A,P,Q,arm,h,k,g⟩ := choose_vertical (Z:=Y) he ha hd leftZ (lt_abs.mp low) heps
    exact ⟨A,P,Q,arm,h,k,g.swap⟩
  have hy := slope hY (le_of_not_gt high)
  have hz := slope hZ (le_of_not_gt low)
  rcases extremal hY hZ (le_of_not_gt high) (le_of_not_gt low) gap with ⟨y,z⟩|⟨z,y⟩
  · obtain ⟨P,Q,h,k,g⟩ := strict_move (e:=e) ha hy hz heps
    have kY : Y = (Y.1,Y.1) := Prod.ext rfl y
    have kZ : Z = (Z.1,-Z.1) := Prod.ext rfl z
    rw [← kY,← kZ] at g
    exact ⟨_,P,Q,.inl rfl,h,k,g⟩
  obtain ⟨P,Q,h,k,g⟩ := strict_move (e:=e) ha hz hy heps
  have kY : Y = (Y.1,-Y.1) := Prod.ext rfl y
  have kZ : Z = (Z.1,Z.1) := Prod.ext rfl z
  rw [← kY,← kZ] at g
  exact ⟨_,P,Q,.inl rfl,h,k,g.swap⟩

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.strong_neighbor
