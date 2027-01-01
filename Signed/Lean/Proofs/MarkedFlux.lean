import BridgeFixed

/-! A cut in a signed tree has a nonnegative outgoing slope whenever
its incoming slope is nonnegative. Symbolic rays also handle zero arms. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Motion Oct.Lattice
variable {M J : Type} {A : Tree M J} {t : ℝ} {n : XY}

def rayWeight (t : ℝ) : Colour → ℝ
  | 0 => 1+q*t
  | 1 => (1-(1-u)*t)/u
  | _ => 1

theorem rayWeight_pos (lo : 0 ≤ t) (hi : t ≤ 1) (c : Colour) :
    0 < rayWeight t c := by
  fin_cases c
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg q_nn lo)
  · have l : 0 < 1-u := by unfold u;linarith [r_hi]
    exact div_pos (by linarith [mul_le_of_le_one_right l.le hi,u_pos]) u_pos
  · exact zero_lt_one

theorem weighted_balance (t : ℝ) :
    Motion.Balanced (fun c => rayWeight t c • ray t c) := by
  apply Prod.ext
  · simp [rayWeight,ray,div_mul_cancel₀ _ u_pos.ne']
    unfold q u
    ring
  · simp [rayWeight,ray,div_mul_cancel₀ _ u_pos.ne']

def slope (A : Tree M J) (t : ℝ) (n : XY) (e : M ⊕ J) :=
  A.sgn e * dot n (ray t (A.colour e))

theorem child_slope (lo : 0 ≤ t) (hi : t ≤ 1) {j : J}
    (h : 0 ≤ slope A t n (.inr j)) :
    ∃ b, 0 ≤ slope A t n (A.child j b) := by
  let e : M ⊕ J := .inr j
  let f := A.child j true
  let g := A.child j false
  have eq := balance_permute (weighted_balance t) (A.colour e) (A.colour f) (A.colour g)
    (A.before j true) (A.before j false) (A.after j)
  have ev := congrArg (fun v => dot n v) eq
  have data : rayWeight t (A.colour e) * slope A t n e =
      rayWeight t (A.colour f) * slope A t n f + rayWeight t (A.colour g) * slope A t n g := by
    have sg : A.sgn g = - A.sgn e := A.flip j false
    have sf : A.sgn f = - A.sgn e := A.flip j true
    unfold slope
    rw [sg,sf]
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Prod.fst_zero,Prod.snd_zero] at ev ⊢
    linear_combination A.sgn e * ev
  by_contra! k
  exact (add_neg (mul_neg_of_pos_of_neg (rayWeight_pos lo hi _) (k true))
    (mul_neg_of_pos_of_neg (rayWeight_pos lo hi _) (k false))).not_ge
      ((mul_nonneg (rayWeight_pos lo hi _).le h).trans_eq data)

variable [Fintype M] [Fintype J]
theorem slope_exclusion (lo : 0 ≤ t) (hi : t ≤ 1) (E : Tree.Node M J → Prop)
    (root : ¬ E none) (leaves : ∀ m, ¬ E (some (.inl m)))
    (go : ∀ e, E (A.parent e) → 0 ≤ slope A t n e → E (some e))
    (back : ∀ e, E (some e) → slope A t n e ≤ 0 → E (A.parent e)) :
    ∀ x, ¬ E x := by
  let d := Finset.univ.sup A.depth
  have hd (e : M ⊕ J) : A.depth e ≤ d := Finset.le_sup (f:=A.depth) (Finset.mem_univ _)
  have neg : ∀ k e, d - A.depth e < k → E (some e) → slope A t n e < 0 := by
    intro k
    induction k with
    | zero => intro e h; omega
    | succ k ih =>
      rintro (m|j) depth mem
      · exact (leaves _ mem).elim
      by_contra! h
      obtain ⟨b,w⟩ := child_slope lo hi h
      have m : E (A.parent (A.child j b)) := by
        simpa only [Tree.child,Tree.parent,Equiv.symm_apply_apply,Option.map_some] using mem
      have g := A.step j b
      change A.depth (.inr j) < A.depth (A.child j b) at g
      exact w.not_gt (ih _ (by have := hd (A.child j b); omega) (go _ m w))
  have no : ∀ k e, A.depth e < k → ¬ E (some e) := by
    intro k
    induction k with
    | zero => intro e h;omega
    | succ k ih =>
      intro e depth mem
      have m := back e mem (neg (d+1) e (by omega) mem).le
      unfold Tree.parent at m
      cases eq : A.outgoing.symm e with
      | none => rw [eq] at m;exact root m
      | some v =>
        rcases v with ⟨j,b⟩
        rw [eq] at m
        exact ih (.inr j) (by have := A.parent_lt eq;omega) m
  rintro (_|e)
  · exact root
  exact no (A.depth e+1) _ (by omega)

end Oct.Marked
