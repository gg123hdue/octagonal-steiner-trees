import OctDiameter
import MarkedViolation
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

/- The ambient type can be infinite. Only the finite vertex set enters the argument. -/
def Fails (m : ℕ) :=
  ∃ (V : Type) (_ : DecidableEq V) (D : Complex V) (s : Finset (Label D)) (x : V → Vec),
    Polygon D ∧ Valid D (dev x) ∧ s.card = m ∧ cost D s x < alpha * plain D s x

def Least (m : ℕ) := Fails m ∧ ∀ k < m, ¬ Fails k

def Bad (m j : ℕ) (R : ℝ) {V : Type} [DecidableEq V]
    (D : Complex V) (x : V → Vec) :=
  Violation D (dev x) (Rounded.ofPlane j) (alpha/R) m

def Witness (m j : ℕ) (R : ℝ) (k : ℕ) :=
  ∃ (V : Type) (_ : DecidableEq V) (D : Complex V) (x : V → Vec),
    Polygon D ∧ Valid D (dev x) ∧ (vertices D).card = k ∧ Bad m j R D x

structure Scale (m j : ℕ) (R : ℝ) : Prop where
  first : Least m
  large : 1 < R
  squeeze : kappa j < R

structure Minimal (m j : ℕ) (R : ℝ) (k : ℕ) : Prop extends Scale m j R where
  exists_bad : Witness m j R k
  earlier : ∀ l < k, ¬ Witness m j R l

variable {V : Type} [DecidableEq V] {D : Complex V} {s : Finset (Label D)}
  {x : V → Vec} {i t : Label D} {m j k : ℕ} {R r : ℝ}

theorem least_of_bad (h : Polygon D) (v : Valid D (dev x))
    (bad : cost D s x < alpha * plain D s x) : ∃ m, Least m ∧ m ≤ s.card := by
  have a : Fails s.card := ⟨V,_,D,s,x,h,v,rfl,bad⟩
  have e := show ∃ n, Fails n from ⟨_,a⟩
  exact ⟨Nat.find e,⟨Nat.find_spec e,fun _ lt => Nat.find_min e lt⟩,Nat.find_min' e a⟩

theorem Least.three (l : Least m) : 3 ≤ m := by
  obtain ⟨W,_,B,t,y,g,_,rfl,h⟩ := l.1
  exact many g y h

theorem Least.smaller (l : Least m) (h : Polygon D) (v : Valid D (dev x))
    (hs : s.card < m) : alpha * plain D s x ≤ cost D s x :=
  le_of_not_gt (fun bad => l.2 _ hs ⟨V,_,D,s,x,h,v,rfl,bad⟩)

theorem scale_pos (h : 1 < R) : 0 < R := zero_lt_one.trans h

theorem bad_iff (h : 1 < R) :
    cost D s x < (alpha/R) * charge D s j x ↔ R * cost D s x < alpha * charge D s j x := by
  rw [div_mul_eq_mul_div,lt_div_iff₀ (scale_pos h),mul_comm R]

theorem bad_unfold (h : 1 < R) :
    Bad m j R D x ↔ ∃ s : Finset (Label D), s.card ≤ m ∧
      R * cost D s x < alpha * charge D s j x := by
  simp_rw [← bad_iff h]
  exact Iff.rfl

theorem Least.sequence (l : Least m) :
    ∃ R : ℝ, 1 < R ∧ ∀ᶠ j in atTop, ∃ k, Minimal m j R k := by
  obtain ⟨W,_,B,t,y,g,v,ey,h⟩ := l.1
  have w0 : 0 < plain B t y :=
    pos_of_mul_pos_right ((nonneg g t y).trans_lt h) alpha_pos.le
  have c0 := positive_plain g y w0
  obtain ⟨R,hR,hR'⟩ := exists_between ((lt_div_iff₀ c0).mpr (by simpa using h) :
    1 < alpha * plain B t y / cost B t y)
  refine ⟨R,hR,?_⟩
  filter_upwards [kappa_one.eventually (gt_mem_nhds hR)] with j hj
  have bad : Bad m j R B y := (bad_unfold hR).mpr ⟨t,ey.le,
    ((lt_div_iff₀ c0).mp hR').trans_le
      (mul_le_mul_of_nonneg_left (bounds g t j y).1 alpha_pos.le)⟩
  have e : ∃ k, Witness m j R k := ⟨_,W,_,B,y,g,v,rfl,bad⟩
  exact ⟨Nat.find e,⟨⟨l,hR,hj⟩,Nat.find_spec e,fun _ lt => Nat.find_min e lt⟩⟩

theorem Scale.implies (a : Scale m j R) (h : Polygon D)
    (b : R * cost D s x < alpha * charge D s j x) :
    cost D s x < alpha * plain D s x := by
  have u : alpha * charge D s j x ≤ kappa j * (alpha * plain D s x) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bounds h s j x).2 alpha_pos.le
  have z := mul_le_mul_of_nonneg_right a.squeeze.le (nonneg h s x)
  exact lt_of_mul_lt_mul_left (z.trans_lt (b.trans_le u)) (kappa_pos j).le

theorem Scale.all_marks (a : Scale m j R) (h : Polygon D)
    (v : Valid D (dev x)) (hs : s.card ≤ m)
    (b : R * cost D s x < alpha * charge D s j x) : s.card=m := by
  exact hs.eq_or_lt.resolve_right (fun lt =>
    (not_le.mpr (a.implies h b)) (a.first.smaller h v lt))

theorem Scale.subprice (a : Scale m j R) (h : Polygon D) (v : Valid D (dev x))
    (hs : s.card < m) : alpha * charge D s j x ≤ kappa j * cost D s x := by
  refine le_trans (mul_le_mul_of_nonneg_left (bounds h s j x).2 alpha_pos.le) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a.first.smaller h v hs) (kappa_pos j).le

end Oct.Extremal
