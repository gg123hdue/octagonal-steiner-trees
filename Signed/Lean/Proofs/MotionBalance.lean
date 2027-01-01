import MotionTree

/-! Summing signed linear forms over all edges cancels every internal
junction. This derives both length conservation and transversality of
the mixed parameter from the combinatorics of the tree. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Motion.Tree
open Oct.Lattice

variable {M J : Type} (T : Tree M J)

def pairing (g : Colour → ℝ × ℝ) (e : M ⊕ J) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun x := T.sgn e * dot (g (T.colour e)) x
  map_add' x y := by simp [dot_add, mul_add]
  map_smul' c x := by simp [dot]; ring

theorem fork_balance {g : Colour → ℝ × ℝ} (hg : Balanced g)
    (j : J) (z : ℝ × ℝ) :
    T.pairing g (T.child j true) z + T.pairing g (T.child j false) z =
    T.pairing g (.inr j) z := by
  have hb := balance_permute hg _ _ _ (T.before j true) (T.before j false) (T.after j)
  have h : dot (g (T.colour (.inr j))) z + dot (g (T.colour (T.child j true))) z +
      dot (g (T.colour (T.child j false))) z = 0 := by
    rw [← show dot (g (T.colour (.inr j)) + g (T.colour (T.child j true)) +
      g (T.colour (T.child j false))) z =
        dot (g (T.colour (.inr j))) z + dot (g (T.colour (T.child j true))) z +
        dot (g (T.colour (T.child j false))) z by simp [dot]; ring]
    rw [hb]
    simp [dot]
  simp only [pairing, LinearMap.coe_mk, AddHom.coe_mk, child, T.flip]
  unfold child at h
  linear_combination -T.sgn (.inr j)*h

theorem pairing_diff (g : Colour → ℝ × ℝ) (e : M ⊕ J) (t : ℝ) (l : M ⊕ J → ℝ) :
    T.pairing g e (T.diff t l e) = l e * dot (g (T.colour e)) (ray t (T.colour e)) := by
  change T.pairing g e ((T.sgn e * l e) • ray t (T.colour e)) = _
  rw [map_smul, smul_eq_mul]
  change _ * (T.sgn e * _) = _
  rw [mul_mul_mul_comm, T.unit, one_mul]

variable [Fintype M]

def reading (g : Colour → ℝ × ℝ) : (M → ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ m, T.pairing g (.inl m) (p m)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

variable [Fintype J]

theorem cancellation {g : Colour → ℝ × ℝ} (hg : Balanced g)
    (t : ℝ) (l : M ⊕ J → ℝ) :
    T.reading g (T.leaf t l) = ∑ e, l e * dot (g (T.colour e)) (ray t (T.colour e)) := by
  have aux : ∑ e, (T.pairing g e (T.position t e l) - T.pairing g e (T.diff t l e)) =
      ∑ j, T.pairing g (.inr j) (T.position t (.inr j) l) := by
    rw [← T.outgoing.sum_comp, Fintype.sum_option, T.first, sub_self, zero_add,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_bool]
    have link (b : Bool) : T.position t (T.outgoing (some (j,b))) l =
        T.position t (.inr j) l + T.diff t l (T.outgoing (some (j,b))) := T.next _ _ _ _
    simp only [link, map_add, add_sub_cancel_right]
    exact T.fork_balance hg j _
  rw [Finset.sum_sub_distrib, Fintype.sum_sum_type] at aux
  simp only [T.pairing_diff] at aux
  change ∑ m, T.pairing g (.inl m) (T.position t (.inl m) l) = _
  linarith

theorem read_length (t : ℝ) (l : M ⊕ J → ℝ) :
    T.reading force (T.leaf t l) = ∑ e, l e := by
  simp [T.cancellation force_balanced, force_eval]

def third_length (l : M ⊕ J → ℝ) : ℝ := ∑ e, if T.colour e = 2 then l e else 0

theorem read_normal (s t : ℝ) (l : M ⊕ J → ℝ) :
    T.reading (normal s) (T.leaf t l) = -u*(t-s)*T.third_length l := by
  rw [T.cancellation (normal_balanced s), third_length, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [normal_eval]
  split <;> ring

theorem third_pos [Nonempty J] (l : M ⊕ J → ℝ) (h : ∀ e, 0 < l e) :
    0 < T.third_length l := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have old : T.colour (.inr j) = 2 ∨ T.colour (T.child j true) = 2 ∨
      T.colour (T.child j false) = 2 := by
    have h1 : T.colour (.inr j) ≠ T.colour (T.child j true) := T.before j true
    have h2 : T.colour (.inr j) ≠ T.colour (T.child j false) := T.before j false
    have h3 : T.colour (T.child j true) ≠ T.colour (T.child j false) := T.after j
    have all : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → i = 2 ∨ j = 2 ∨ k = 2 :=
      by decide
    exact all _ _ _ h1 h2 h3
  have hex : ∃ e, T.colour e = 2 := by
    rcases old with he | he | he <;> exact ⟨_,he⟩
  obtain ⟨e,he⟩ := hex
  unfold third_length
  exact Finset.sum_pos' (fun i _ => by split; exact (h i).le; exact le_rfl)
    ⟨e, Finset.mem_univ _, by simpa [he] using h e⟩

/-- A transverse derivative at every positive length vector with a junction. -/
theorem transverse [Nonempty J] (s : ℝ) (l : M ⊕ J → ℝ) (h : ∀ e, 0 < l e) :
    T.reading (normal s) ((T.leaf 1 - T.leaf 0) l) ≠ 0 := by
  have he : T.reading (normal s) ((T.leaf 1 - T.leaf 0) l) = -u*T.third_length l := by
    rw [LinearMap.sub_apply, map_sub, T.read_normal, T.read_normal]
    ring
  rw [he]
  exact mul_ne_zero (neg_ne_zero.mpr u_pos.ne') (T.third_pos l h).ne'

/-- The total developed octagonal length really is the sum of the lengths. -/
theorem cost {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (l : M ⊕ J → ℝ) (h : ∀ e, 0 ≤ l e) :
    ∑ e, N (T.diff t l e) = ∑ e, l e := by
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hs : |T.sgn e| = 1 := by
    have hh := T.unit e
    rcases le_total (T.sgn e) 0 with hn | hp
    · rw [abs_of_nonpos hn]
      nlinarith
    · rw [abs_of_nonneg hp]
      nlinarith
  change N ((T.sgn e * l e) • ray t (T.colour e)) = _
  rw [N_smul, abs_mul, hs, abs_of_nonneg (h e), ray_unit ht hu, one_mul, mul_one]

end Oct.Motion.Tree
