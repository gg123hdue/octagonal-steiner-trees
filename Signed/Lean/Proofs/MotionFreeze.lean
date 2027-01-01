import MotionDrawing

/-! A finite code captures the actual rooted tree, independently of
the unbounded natural-number depth witness used for recursive integration.
All lift data can be transported along code equality. -/

set_option autoImplicit false
noncomputable section
open Filter
namespace Oct.Motion.Tree

variable {M J : Type}

abbrev Code (M J : Type) := (Option (J × Bool) → M ⊕ J) × ((M ⊕ J) → Bool × Colour)

def code (T : Tree M J) : Code M J :=
  (T.outgoing, fun e => (decide (T.sgn e = 1), T.colour e))

variable {T R : Tree M J} (c : T.code = R.code)

include c

theorem outgoing_eq : T.outgoing = R.outgoing :=
  Equiv.ext (fun i => congrFun (congrArg Prod.fst c) i)

theorem parent_eq (e : M ⊕ J) : T.parent e = R.parent e := by
  unfold parent
  rw [outgoing_eq c]

theorem sgn_eq (e : M ⊕ J) : T.sgn e = R.sgn e := by
  have eq : decide (T.sgn e = 1) = decide (R.sgn e = 1) :=
    congrArg Prod.fst (congrFun (congrArg Prod.snd c) e)
  have pm (S : Tree M J) : S.sgn e = 1 ∨ S.sgn e = -1 := by
    rcases mul_eq_zero.mp (show (S.sgn e-1)*(S.sgn e+1) = 0 by nlinarith [S.unit e])
      with h|h <;> [left;right] <;> linarith
  rcases pm T with a|a <;> rcases pm R with b|b <;> norm_num [a,b] at eq <;> rw [a,b]

theorem colour_eq (e : M ⊕ J) : T.colour e = R.colour e :=
  congrArg Prod.snd (congrFun (congrArg Prod.snd c) e)

theorem diff_eq (t : ℝ) (len : M ⊕ J → ℝ) (e : M ⊕ J) :
    T.diff t len e = R.diff t len e := by
  simp only [diff, LinearMap.coe_mk, AddHom.coe_mk, sgn_eq c, colour_eq c]

theorem node_eq (t : ℝ) (len : M ⊕ J → ℝ) (x : Node M J) :
    T.nodePoint t len x = R.nodePoint t len x := by
  rcases x with _ | e
  · rfl
  suffices ∀ k : ℕ, ∀ e : M ⊕ J, T.depth e < k →
      T.nodePoint t len (some e) = R.nodePoint t len (some e) from
    this (T.depth e+1) e (by omega)
  intro k
  induction k with
  | zero => intro e he; omega
  | succ k ih =>
    intro e he
    have ep : T.nodePoint t len (T.parent e) = R.nodePoint t len (T.parent e) := by
      unfold parent
      cases h : T.outgoing.symm e with
      | none => rfl
      | some p =>
        rcases p with ⟨j,b⟩
        exact ih (.inr j) (by have := T.parent_lt h; omega)
    have h := T.difference t len e
    rw [ep,parent_eq c,diff_eq c,← R.difference] at h
    exact sub_left_inj.mp h

omit c in
theorem freeze [Finite M] [Finite J] {ι : Type*} (l : Ultrafilter ι) (a : ι → Tree M J) :
    ∃ R : Tree M J, ∀ᶠ i in (l : Filter ι), (a i).code = R.code := by
  have h : ∀ᶠ i in (l : Filter ι), ∃ b, (a i).code = b :=
    Eventually.of_forall (fun _ => ⟨_,rfl⟩)
  obtain ⟨b,hb⟩ := frequently_exists.mp h.frequently
  have e := (Ultrafilter.frequently_iff_eventually (f:=l)).mp hb
  obtain ⟨i,rfl⟩ := e.exists
  exact ⟨a i,e⟩

end Oct.Motion.Tree
