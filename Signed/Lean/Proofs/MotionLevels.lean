import OctMST
import MotionCore

/-! The level coordinates are the *actual* distinct positive entries of the
old bottleneck array.  Pairwise comparisons (including ties) only need
to be preserved on a finite set. -/

noncomputable section
open Filter Oct.MST
open scoped Topology
namespace Oct.Motion

variable {V : Type} [Fintype V]

def positives (B : V → V → ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (V × V)).image (fun p => B p.1 p.2)).filter (0 < ·)

abbrev Level (B : V → V → ℝ) := ↥(positives B)

variable {B D : V → V → ℝ}

theorem mem_levels {r : ℝ} :
    r ∈ positives B ↔ 0 < r ∧ ∃ x y, B x y = r := by
  simp [positives, and_comm]

def delta (η : Level B → ℝ) (r : ℝ) : ℝ :=
  if h : r ∈ positives B then η ⟨r, h⟩ else 0

def shifted (η : Level B → ℝ) (t : ℝ) (x y : V) : ℝ :=
  B x y + t * delta η (B x y)

@[simp] theorem shift_zero (η : Level B → ℝ) : shifted η 0 = B := by
  funext x y
  simp [shifted]

theorem shift_self (h : Ultra B) (η : Level B → ℝ) (t : ℝ) (x : V) :
    shifted η t x x = 0 := by
  simp [shifted, h.self, delta, mem_levels]

theorem shift_symm (h : Ultra B) (η : Level B → ℝ) (t : ℝ) (x y : V) :
    shifted η t x y = shifted η t y x := by
  simp only [shifted, h.symm x y]

theorem shift_continuous (η : Level B → ℝ) (x y : V) :
    ContinuousAt (fun t => shifted η t x y) 0 :=
  continuousAt_const.add (continuousAt_id.mul continuousAt_const)

def Refines (B C : V → V → ℝ) : Prop :=
  ∀ x y z w, B x y ≤ B z w → C x y ≤ C z w

theorem shift_order (η : Level B → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Refines B (shifted η t) := by
  unfold Refines
  refine eventually_all.mpr (fun x => eventually_all.mpr (fun y =>
    eventually_all.mpr (fun z => eventually_all.mpr (fun w => ?_))))
  by_cases h : B x y < B z w
  · have hlt := (shift_continuous η x y).eventually_lt (shift_continuous η z w)
      (by simpa using h)
    filter_upwards [hlt] with t ht _
    exact ht.le
  · refine Eventually.of_forall (fun t he => ?_)
    simp only [shifted, le_antisymm he (le_of_not_gt h), le_refl]

theorem shift_ultra (h : Ultra B) {η : Level B → ℝ} {t : ℝ}
    (ho : Refines B (shifted η t)) : Ultra (shifted η t) where
  self := shift_self h η t
  symm := shift_symm h η t
  tri := by
    intro x y z
    exact le_max_iff.mpr ((le_max_iff.mp (h.tri x y z)).imp
      (ho x z x y) (ho x z y z))
  nonneg := by
    intro x y
    have := ho x x x y (by rw [h.self]; exact h.nonneg _ _)
    rwa [shift_self h] at this

/-- If all old distances are positive off the diagonal, one independent
positive level makes the shifted off-diagonal array constant. -/
theorem shift_single (hp : ∀ x y, x ≠ y → 0 < B x y)
    (one : Fintype.card (Level B) = 1) (η : Level B → ℝ) (t : ℝ) :
    ∀ x y z w, x ≠ y → z ≠ w → shifted η t x y = shifted η t z w := by
  obtain ⟨l, hl⟩ := Fintype.card_eq_one_iff.mp one
  intro x y z w hxy hzw
  have he : B x y = B z w := congrArg Subtype.val
    ((hl ⟨_, mem_levels.mpr ⟨hp x y hxy, x, y, rfl⟩⟩).trans
      (hl ⟨_, mem_levels.mpr ⟨hp z w hzw, z, w, rfl⟩⟩).symm)
  simp only [shifted, he]

/-- Attained threshold witnesses. Only the indicated direction of the
minimax comparison is needed for the perturbed arrays. -/
def Attains (D B : V → V → ℝ) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun i j => D i j ≤ B x y) x y

omit [Fintype V] in
theorem reach_bound {C : V → V → ℝ} (hc : Ultra C) (h : ∀ x y, C x y ≤ D x y)
    {x y : V} {r : ℝ} (hr : 0 ≤ r)
    (path : Relation.ReflTransGen (fun i j => D i j ≤ r) x y) : C x y ≤ r := by
  induction path with
  | refl => rwa [hc.self]
  | @tail y z _ hstep ih =>
    exact (hc.tri x y z).trans (max_le ih ((h y z).trans hstep))

omit [Fintype V] in
theorem bottle_bound {C : V → V → ℝ} (hc : Ultra C) (h : ∀ x y, C x y ≤ D x y)
    (hp : ∀ x y, 0 ≤ B x y) (path : Attains D B) (x y : V) : C x y ≤ B x y :=
  reach_bound hc h (hp x y) (path x y)

omit [Fintype V] in
/-- A positive threshold on an attaining path is the cost and the
bottleneck of some single step. No MST edge-exchange theorem is needed. -/
theorem level_step (h : Ultra B) (hle : ∀ x y, B x y ≤ D x y)
    (path : Attains D B) {r : ℝ} (hr : 0 < r) (x y : V) (hxy : B x y = r) :
    ∃ i j, i ≠ j ∧ B i j = D i j ∧ B i j = r := by
  by_contra hn
  have strict : ∀ i j, D i j ≤ r → B i j < r := by
    intro i j he
    rcases lt_or_eq_of_le ((hle i j).trans he) with k | k
    · exact k
    · have hij : i ≠ j := by
        rintro rfl
        rw [h.self] at k
        exact hr.ne k
      exact False.elim (hn ⟨i, j, hij, le_antisymm (hle _ _) (he.trans_eq k.symm), k⟩)
  have p := path x y
  rw [hxy] at p
  have ht : ∀ i j, Relation.ReflTransGen (fun a b => D a b ≤ r) i j → B i j < r := by
    intro i j chain
    induction chain with
    | refl => rwa [h.self]
    | @tail j k _ step ih =>
      exact (h.tri i j k).trans_lt (max_lt ih (strict _ _ step))
  exact (ht _ _ p).ne hxy

def Pair (a b x y : V) : Prop := x = a ∧ y = b ∨ x = b ∧ y = a

omit [Fintype V] in
theorem pair_trans {a b x y z : V}
    (h : x = y ∨ Pair a b x y) (k : y = z ∨ Pair a b y z) :
    x = z ∨ Pair a b x z := by
  unfold Pair at *
  grind

omit [Fintype V] in
/-- Deleting one edge can only join its two endpoints below a common
threshold, even when a path traverses the edge repeatedly. -/
theorem bottle_except {C : V → V → ℝ} (hc : Ultra C)
    (flat : ∀ x y z w, x ≠ y → z ≠ w → C x y = C z w)
    (a b : V) (h : ∀ x y, ¬Pair a b x y → C x y ≤ D x y)
    (hp : ∀ x y, 0 ≤ B x y) (path : Attains D B)
    (x y : V) (hxy : ¬Pair a b x y) : C x y ≤ B x y := by
  by_cases he : x = y
  · subst y
    rw [hc.self]
    exact hp _ _
  by_contra! hlo
  have hstep : ∀ i j, D i j ≤ B x y → i = j ∨ Pair a b i j := by
    intro i j hij
    by_contra! hn
    exact (not_le.mpr hlo) ((flat x y i j he hn.1).le.trans ((h i j hn.2).trans hij))
  have hreach : ∀ i j, Relation.ReflTransGen (fun u v => D u v ≤ B x y) i j →
      i = j ∨ Pair a b i j := by
    intro i j p
    induction p with
    | refl => exact Or.inl rfl
    | tail _ st ih => exact pair_trans ih (hstep _ _ st)
  exact hxy ((hreach x y (path x y)).resolve_left he)

end Oct.Motion
