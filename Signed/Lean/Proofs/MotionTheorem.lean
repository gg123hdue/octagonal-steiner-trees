import MotionActive

/-! End-to-end rank reduction. The geometric input consists of a developed
family of intrinsic metrics and a rounded-turn witness for interlacing
boundary endpoints. No Euler inequality, level count, or affine assertion
about a spanning cost is assumed. -/

set_option autoImplicit false
noncomputable section
open Filter Module Oct.MST
open scoped Topology
namespace Oct.Motion

variable {V W : Type} [AddCommGroup W] [Module ℝ W]

def flatten : (V → XY) →ₗ[ℝ] ((V × Bool) → ℝ) where
  toFun p i := if i.2 then (p i.1).1 else (p i.1).2
  map_add' x y := by funext i; cases i with | mk i b => cases b <;> rfl
  map_smul' c x := by funext i; cases i with | mk i b => cases b <;> rfl

theorem flatten_inj : Function.Injective (flatten (V := V)) := by
  intro x y h
  funext i
  exact Prod.ext (congrFun h (i,true)) (congrFun h (i,false))

/-- The order starts at a mark. Only consecutive pairs in the linear
order will need to be deleted, so the last-to-first pair can be ignored. -/
structure Boundary (A : Arcs) (f : Frame V ↥A W) (n : ℕ) where
  order : ℕ → V
  covers : ∀ x, ∃ i < n, order i = x
  sorted : Ordered A
  bounded : ∀ e ∈ A, e.2 < n
  fst : ∀ e, f.left e = order e.val.1
  snd : ∀ e, f.right e = order e.val.2
  chart : ∀ a i c j : ℕ, (a,c) ∈ A → (i,j) ∈ A → a < i → i < c → c < j →
    Rounded f.D (order a) (order i) (order c) (order j)

variable {A : Arcs} {f : Frame V ↥A W} {n : ℕ}

theorem Boundary.noninterlacing (q : Boundary A f n) : NoCross A := by
  refine no_crossing q.order f.ultra.tri f.ultra.symm f.bound ?_ q.chart
  intro e he
  have h := f.active ⟨e,he⟩
  rw [q.fst, q.snd] at h
  exact h

variable [Fintype V] [DecidableEq V]

def Unchecked (q : Boundary A f n) (s : Finset V) (T : Finset (V × V)) : Prop :=
  ∀ i, i+1 < n → q.order i ∈ s → q.order (i+1) ∉ s →
    (q.order i, q.order (i+1)) ∉ T ∧ (q.order (i+1), q.order i) ∉ T

theorem delete_choice (q : Boundary A f n) {s : Finset V} {T : Finset (V × V)}
    (h0 : q.order 0 ∈ s) (ht : Unchecked q s T) (hfill : Fills A 0 (n-1))
    (hf : s ≠ Finset.univ) :
    ∃ bad : ↥A, ∀ x y, Protected s T x y → ¬Pair (f.left bad) (f.right bad) x y := by
  have hx : ∃ x, x ∉ s := by
    by_contra! h
    exact hf (Finset.eq_univ_of_forall h)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨i,hi,rfl⟩ := q.covers x
  obtain ⟨j,hj,hm,hu⟩ := adjacent_cut (P := fun i => q.order i ∈ s) h0 ⟨i,hi,hx⟩
  let bad : ↥A := ⟨(j,j+1), hfill.boundary j (Nat.zero_le _) (by omega)⟩
  refine ⟨bad, ?_⟩
  intro a b hp
  rw [q.fst, q.snd]
  change ¬ Pair (q.order j) (q.order (j+1)) a b
  have ht' := ht j hj hm hu
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hp.elim (fun h => hu h.2) ht'.1
  · exact hp.elim (fun h => hu h.1) ht'.2


variable [FiniteDimensional ℝ W]

/-- Finite comparison-level rigidity. The conclusion is a combinatorial
triangulation with common straight developed side length. Realization of
the triangular cells by homeomorphisms is a separate geometric step. -/
theorem varying_levels (q : Boundary A f (Fintype.card V))
    {s : Finset V} {T : Finset (V × V)} {D : W → ℝ → ℝ}
    {α ε : ℝ} (ha : 0 ≤ α) (he : 0 ≤ ε) (hd : Bonus f.b D T)
    (h0 : q.order 0 ∈ s) (ht : Unchecked q s T)
    (hm : LexMax (flatten f.p) (flatten.comp f.X) (score α ε s f.b D))
    (mixed : Prop) (hn : 3 ≤ Fintype.card V)
    (hW : 2 * Fintype.card V ≤ finrank ℝ W + 4)
    (hmix : mixed → 2 * Fintype.card V ≤ finrank ℝ W + 3) :
    ¬mixed ∧ s = Finset.univ ∧ Fintype.card (Level f.B) = 1 ∧
    A.card + 3 = 2 * Fintype.card V ∧ finrank ℝ W + 4 = 2 * Fintype.card V ∧
    Fills A 0 (Fintype.card V - 1) ∧
    ∃ c : ℝ, 0 < c ∧ (∀ x y, x ≠ y → f.B x y = c) ∧
      (∀ e, f.D (f.left e) (f.right e) = c ∧
        f.G (f.p (f.left e) - f.p (f.right e)) = c) := by
  have hx : Function.Injective (flatten.comp f.X) := flatten_inj.comp f.injective
  have bz : ∀ v, f.b v 0 = f.B := fun v => by unfold Frame.b; rw [f.zero]
  have mid : ∀ v (η : Level f.B → ℝ), (∀ e, f.A e v = η (f.index e)) →
      Midpoint (score α ε s f.b D) v := by
    intro v η eqs
    apply score_midpoint ha he hd v (bz v) η
    filter_upwards [f.full_bound v η eqs] with t k x y _
    exact k x y
  obtain ⟨cap, fill⟩ := chord_count (by omega : 2 ≤ Fintype.card V)
    q.sorted q.bounded q.noninterlacing
  have heq : Fintype.card ↥A = A.card := Fintype.card_coe _
  have hpos : 0 < Fintype.card (Level f.B) := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x,y,h⟩ := exists_pair_ne V
    exact Fintype.card_pos_iff.mpr ⟨⟨_,mem_levels.mpr ⟨f.positive x y h, x, y, rfl⟩⟩⟩
  have hdel : Fintype.card (Level f.B) = 1 → Fintype.card ↥A + 3 = 2*Fintype.card V →
      s ≠ Finset.univ → ∃ bad : ↥A, ∀ v (η : Level f.B → ℝ),
      (∀ e, e ≠ bad → f.A e v = η (f.index e)) → Midpoint (score α ε s f.b D) v := by
    intro one sat free
    obtain ⟨bad,ok⟩ := delete_choice q h0 ht (fill (by omega)) free
    refine ⟨bad, fun v η eqs => ?_⟩
    apply score_midpoint ha he hd v (bz v) η
    filter_upwards [f.deleted_bound one bad v η eqs] with t k x y hp
    exact k x y (ok x y hp)
  obtain ⟨pure, allm, one, sat, dim⟩ := rank_rigidity hx hm f.A f.index f.onto mid
    (Fintype.card V) mixed (s ≠ Finset.univ) hn hpos hW hmix (by omega) hdel
  obtain ⟨l,hl⟩ := Fintype.card_eq_one_iff.mp one
  have common : ∀ x y, x ≠ y → f.B x y = l.val := fun x y h =>
    congrArg Subtype.val (hl ⟨_, mem_levels.mpr ⟨f.positive _ _ h, x, y, rfl⟩⟩)
  refine ⟨pure, not_not.mp allm, one, by omega, dim, fill (by omega),
    l.val, (mem_levels.mp l.property).1, common, ?_⟩
  intro e
  have hc := (f.active e).symm.trans (common _ _ (f.sep e))
  exact ⟨hc, (f.straight e).trans hc⟩

end Oct.Motion
