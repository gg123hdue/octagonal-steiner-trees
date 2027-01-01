import MotionLevels

/-! Lower supports for the marked spanning cost and the least of fixed
tested bottlenecks. Ties of arbitrary multiplicity are allowed. -/

noncomputable section
open Filter Oct.MST
open scoped Topology
namespace Oct.Motion

variable {V W : Type} {B C : V → V → ℝ}

theorem fee_follow {s : Finset V} {x y : V} (hy : y ∈ s) (eq : fee B s x = B x y)
    (h : Refines B C) : fee C s x = C x y := by
  obtain ⟨z,hz,e⟩ := fee_eq C ⟨_,hy⟩ x
  refine le_antisymm (fee_le C hy x) ?_
  rw [e]
  exact h x y x z (eq.symm.le.trans (fee_le B hz x))

variable [DecidableEq V]

theorem bill_compare (l : List V)
    (h : ∀ x ∈ l, ∀ y ∈ l, B x y ≤ C x y) : bill B l ≤ bill C l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    rw [bill, bill]
    exact add_le_add
      (fee_compare _ _ (fun y hy =>
        h x List.mem_cons_self y (List.mem_cons_of_mem _ (List.mem_toFinset.mp hy))))
      (ih (fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))

theorem mass_compare (s : Finset V)
    (h : ∀ x ∈ s, ∀ y ∈ s, B x y ≤ C x y) : mass B s ≤ mass C s :=
  bill_compare _ (by simpa using h)

variable [Fintype V]

omit [DecidableEq V] in
theorem fee_opposite {η : Level B → ℝ} {t : ℝ} (s : Finset V) (x : V)
    (hp : Refines B (shifted η t)) (hn : Refines B (shifted η (-t))) :
    fee (shifted η t) s x + fee (shifted η (-t)) s x = 2 * fee B s x := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨y,hy,e⟩ := fee_eq B h x
  rw [fee_follow hy e hp, fee_follow hy e hn, e]
  unfold shifted
  ring

theorem mass_opposite {η : Level B → ℝ} {t : ℝ} (s : Finset V)
    (hp : Refines B (shifted η t)) (hn : Refines B (shifted η (-t))) :
    mass (shifted η t) s + mass (shifted η (-t)) s = 2 * mass B s := by
  unfold mass
  induction s.toList with
  | nil => simp [bill]
  | cons x l ih =>
    simp only [bill]
    linarith [fee_opposite l.toFinset x hp hn]

/-- The tested set need not be disjoint from the marks. Diagonals are allowed. -/
def least (C : V → V → ℝ) (T : Finset (V × V)) (h : T.Nonempty) : ℝ :=
  T.inf' h (fun p => C p.1 p.2)

omit [DecidableEq V] [Fintype V] in
theorem least_le (C : V → V → ℝ) {T : Finset (V × V)} {h : T.Nonempty}
    (p : V × V) (hp : p ∈ T) : least C T h ≤ C p.1 p.2 := Finset.inf'_le _ hp

omit [DecidableEq V] [Fintype V] in
theorem least_eq (C : V → V → ℝ) {T : Finset (V × V)} (h : T.Nonempty) :
    ∃ p ∈ T, least C T h = C p.1 p.2 := T.exists_mem_eq_inf' h _

omit [DecidableEq V] [Fintype V] in
theorem least_follow {T : Finset (V × V)} {h : T.Nonempty}
    {p : V × V} (hp : p ∈ T) (e : least B T h = B p.1 p.2)
    (k : Refines B C) : least C T h = C p.1 p.2 := by
  obtain ⟨q,hq,eq⟩ := least_eq C h
  refine le_antisymm (least_le C p hp) ?_
  rw [eq]
  exact k _ _ _ _ (e.symm.le.trans (least_le B q hq))

omit [DecidableEq V] [Fintype V] in
theorem least_compare {T : Finset (V × V)} (h : T.Nonempty)
    (k : ∀ p ∈ T, B p.1 p.2 ≤ C p.1 p.2) : least B T h ≤ least C T h := by
  obtain ⟨p,hp,eq⟩ := least_eq C h
  rw [eq]
  exact (least_le B p hp).trans (k p hp)

omit [DecidableEq V] in
theorem least_opposite {η : Level B → ℝ} {t : ℝ} {T : Finset (V × V)} (h : T.Nonempty)
    (hp : Refines B (shifted η t)) (hn : Refines B (shifted η (-t))) :
    least (shifted η t) T h + least (shifted η (-t)) T h = 2 * least B T h := by
  obtain ⟨p,hp',e⟩ := least_eq B h
  rw [least_follow hp' e hp, least_follow hp' e hn, e]
  unfold shifted
  ring

def Protected (s : Finset V) (T : Finset (V × V)) (x y : V) : Prop :=
  x ∈ s ∧ y ∈ s ∨ (x,y) ∈ T

def Bonus (b : W → ℝ → V → V → ℝ) (D : W → ℝ → ℝ) (T : Finset (V × V)) : Prop :=
  (∀ v, ∃ c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), D v 0 + t * c ≤ D v t) ∨
  ∃ h : T.Nonempty, ∀ v t, D v t = least (b v t) T h

def score (α ε : ℝ) (s : Finset V) (b : W → ℝ → V → V → ℝ) (D : W → ℝ → ℝ)
    (v : W) (t : ℝ) : ℝ := α * mass (b v t) s + ε * D v t

theorem score_midpoint {α ε : ℝ} (ha : 0 ≤ α) (he : 0 ≤ ε)
    {s : Finset V} {T : Finset (V × V)} {b : W → ℝ → V → V → ℝ} {D : W → ℝ → ℝ}
    (hd : Bonus b D T) (v : W) (h0 : b v 0 = B) (η : Level B → ℝ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, Protected s T x y → shifted η t x y ≤ b v t x y) :
    Midpoint (score α ε s b D) v := by
  have ho := both_signs (shift_order η)
  have hb := both_signs h
  have had : Midpoint D v := by
    rcases hd with h | ⟨ht,h⟩
    · obtain ⟨c, hc⟩ := h v
      exact affine_midpoint hc
    · filter_upwards [ho, hb] with t o k
      simp only [h, h0]
      rw [← least_opposite ht o.1 o.2]
      exact add_le_add (least_compare ht (fun p hp => k.1 _ _ (Or.inr hp)))
        (least_compare ht (fun p hp => k.2 _ _ (Or.inr hp)))
  filter_upwards [ho, hb, had] with t o k d
  have hm : 2 * mass B s ≤ mass (b v t) s + mass (b v (-t)) s := by
    rw [← mass_opposite s o.1 o.2]
    exact add_le_add (mass_compare _ (fun x hx y hy => k.1 x y (Or.inl ⟨hx,hy⟩)))
      (mass_compare _ (fun x hx y hy => k.2 x y (Or.inl ⟨hx,hy⟩)))
  simp only [score, h0]
  linarith only [mul_le_mul_of_nonneg_left hm ha, mul_le_mul_of_nonneg_left d he]

end Oct.Motion
