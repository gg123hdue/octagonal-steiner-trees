import OctLatticeFrame
import BridgeSpokes

/-!
Unique polar support on each open sector, in the formal-checker convention.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

/-- Rotate the sector back to the open wedge between east and northeast. -/
def InSector (g : ℕ) (v : ℝ × ℝ) : Prop :=
  0 < (spin g v).2 ∧ (spin g v).2 < (spin g v).1

def UniqueSupport (d v : ℝ × ℝ) : Prop :=
  Polar d ∧ dot d v = N v ∧ ∀ f, Polar f → dot f v = N v → f=d

theorem east_support {x : ℝ × ℝ} (h : 0 < x.2 ∧ x.2 < x.1) :
    UniqueSupport (1,q) x := by
  have hx := h.1.trans h.2
  have hn : N x = x.1 + q*x.2 := by
    rw [N,abs_of_pos hx,abs_of_pos h.1,max_eq_left h.2.le,min_eq_right h.2.le]
  refine ⟨polar_x (by norm_num) (by rw [abs_of_pos q_pos]), ?_,?_⟩
  · simp [dot,hn]
  intro f hf he
  have h1 : f.1 ≤ 1 := by simpa [dot,N] using hf (1,0)
  have h2 : f.1+f.2 ≤ 1+q := by simpa [dot,N] using hf (1,1)
  rw [hn,dot] at he
  have hfx : f.1 = 1 := by
    apply le_antisymm h1
    apply le_of_not_gt
    intro ha
    have h3 := mul_lt_mul_of_pos_right ha (sub_pos.mpr h.2)
    have h4 := mul_le_mul_of_nonneg_right h2 h.1.le
    linarith only [he,h3,h4]
  have hfy : f.2 = q := by
    apply mul_right_cancel₀ h.1.ne'
    rw [hfx] at he
    linarith
  exact Prod.ext hfx hfy

theorem spin_polar {f : ℝ × ℝ} (hf : Polar f) {j : ℕ} (hj : j ≤ 8) :
    Polar (spin j f) := by
  intro x
  have hx := hf (spin (8-j) x)
  rw [N_spin,← spin_dot j,← spin_sum,Nat.add_sub_of_le hj,spin_eight] at hx
  exact hx

theorem spin_injective {j : ℕ} (hj : j ≤ 8) : Function.Injective (spin j) := by
  intro v w h
  have hv := congrArg (spin (8-j)) h
  rw [← spin_sum,← spin_sum,Nat.sub_add_cancel hj,spin_eight,spin_eight] at hv
  exact hv

def normal (g : ℕ) := (Bridge.normal r g).val

private theorem normal_cw {g : ℕ} (hg : g < 7) :
    cw (normal (g+1)) = normal g := by
  have h : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 := by omega
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    apply Prod.ext <;>
    norm_num [cw, normal, Bridge.normal, Bridge.Pt.val, u] <;>
    nlinarith only [r_sq]

theorem spin_normal {g : ℕ} (hg : g < 8) :
    spin g (normal g) = (1,q) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [spin_sum]
    change spin g (cw (normal (g+1))) = _
    rw [normal_cw (by omega)]
    exact ih (by omega)

theorem InSector.unique {v : ℝ × ℝ} {g : ℕ} (h : InSector g v) (hg : g < 8) :
    UniqueSupport (Bridge.normVec r (Disk.heading g)).val v := by
  rw [Bridge.normal_eq]
  change UniqueSupport (normal g) v
  obtain ⟨hp,he,hu⟩ := east_support h
  rw [← spin_normal hg] at hp he hu
  refine ⟨?_,?_,?_⟩
  · intro w
    rw [← spin_dot g, ← N_spin g w]
    exact hp _
  · rw [spin_dot,N_spin] at he
    exact he
  · intro f hf he'
    apply spin_injective hg.le
    exact hu _ (spin_polar hf hg.le) (by rw [spin_dot,N_spin,he'])

theorem InSector.smul {v : ℝ × ℝ} {g : ℕ} {t : ℝ}
    (h : InSector g v) (ht : 0 < t) : InSector g (t • v) := by
  unfold InSector
  rw [spin_smul]
  exact ⟨mul_pos ht h.1,mul_lt_mul_of_pos_left h.2 ht⟩

theorem spin_mod8 (n : ℕ) (v : ℝ × ℝ) : spin (n%8) v = spin n v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 8
    · rw [Nat.mod_eq_of_lt hn]
    · have he := spin_sum (n-8) 8 v
      rw [spin_eight, Nat.sub_add_cancel (by omega)] at he
      rw [show n%8 = (n-8)%8 by omega,ih (n-8) (by omega)]
      exact he.symm

theorem InSector.opposite {v : ℝ × ℝ} {g : ℕ} (h : InSector g v) :
    InSector (g+4) (-v) := by
  unfold InSector
  rw [spin_sum,spin_four,neg_neg]
  exact h

theorem base_sector {p : ℝ} (hp : Small p) (h0 : 0 < p) {i : ℕ} (hi : i < 6) :
    InSector (Disk.sect 0 i) (spoke (A p) (B p) i) := by
  have ea : InSector 0 (A p) := ⟨h0,A_small hp.low.range.2⟩
  have eb : InSector 1 (B p) := by
    have hx := (B_x hp.low).1
    have hy : (B p).1 < (B p).2 := by
      rw [B_y]
      exact in_facet (B_x hp.low).2
    exact ⟨mul_pos u_pos (sub_pos.mpr hy),mul_lt_mul_of_pos_left (by simp only [spin]; linarith) u_pos⟩
  have ec : InSector 2 (B p-A p) := by
    have h : 1/2 + p < u := by
      have hl := hp.2
      unfold q at hl
      unfold u
      linarith [r_lo]
    unfold InSector
    rw [low_diff,spin_two]
    simp only [neg_neg]
    exact ⟨by linarith,in_facet h⟩
  rcases six_cases hi with (rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ea
  · exact eb
  · exact ec
  · exact ea.opposite
  · exact eb.opposite
  · exact (show InSector (2+4) (A p-B p) by simpa only [neg_sub] using ec.opposite)

theorem rotated_sector {p : ℝ} (hp : Small p) (h0 : 0 < p)
    (k : ℕ) {i : ℕ} (hi : i < 6) :
    InSector (Disk.sect k i) (spin (k%4) (spoke (A p) (B p) i)) := by
  have he : (Disk.sect k i + k%4)%8 = Disk.sect 0 i := by
    unfold Disk.sect
    split <;> omega
  unfold InSector
  rw [← spin_sum, ← spin_mod8 (Disk.sect k i + k%4), he]
  exact base_sector hp h0 hi

end
end Oct.Lattice
