import Network
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


/-- Clockwise rotation by 45 degrees followed by dilation by r. -/
def rot (X : Site R) : Site R := ⟨X.x+X.y, X.y-X.x⟩

theorem dir_step (r : R) (hr : r*r=2) (X Y : Site R) (k : Nat) (hk : k < 8) :
    Dir r (rot X) (rot Y) k = r * Dir r X Y ((k+1)%8) := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst k <;>
    simp only [Dir, rot, proj, Nat.reduceMod, Nat.reduceAdd] <;> grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem rot_arm {r : R} (hr : r*r=2) (hp : 0 ≤ r)
    {X Y : Site R} {v : R} (h : Arm r X Y v) : Arm r (rot X) (rot Y) (r*v) := by
  intro i
  change Dir r _ _ i.val ≤ _
  rw [dir_step r hr X Y i.val i.isLt]
  exact mul_le_mul_of_nonneg_left (h ⟨(i.val+1)%8, by omega⟩) hp

theorem rot_cost {r : R} (hr : r*r=2) (hp : 0 ≤ r)
    {X Y : Site R} {v : R} (h : Distance r X Y v) :
    Distance r (rot X) (rot Y) (r*v) := by
  obtain ⟨hb,i,hc⟩ := h
  let j := (i.val+7)%8
  have hj : j < 8 := by unfold j; omega
  refine ⟨rot_arm hr hp (X := X) (Y := Y) hb, ⟨j,hj⟩, ?_⟩
  change Dir r _ _ j = _
  rw [dir_step r hr X Y j hj, show (j+1)%8=i.val by unfold j; omega]
  change Dir r X Y i.val = v at hc
  rw [hc]


theorem rot_span {r m a b c d e f : R} (hp : 0 ≤ r)
    (h : SpanningLower m a b c d e f) :
    SpanningLower (r*m) (r*a) (r*b) (r*c) (r*d) (r*e) (r*f) := by
  unfold SpanningLower at h ⊢
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  replace h0 := mul_le_mul_of_nonneg_left h0 hp
  replace h1 := mul_le_mul_of_nonneg_left h1 hp
  replace h2 := mul_le_mul_of_nonneg_left h2 hp
  replace h3 := mul_le_mul_of_nonneg_left h3 hp
  replace h4 := mul_le_mul_of_nonneg_left h4 hp
  replace h5 := mul_le_mul_of_nonneg_left h5 hp
  replace h6 := mul_le_mul_of_nonneg_left h6 hp
  replace h7 := mul_le_mul_of_nonneg_left h7 hp
  replace h8 := mul_le_mul_of_nonneg_left h8 hp
  replace h9 := mul_le_mul_of_nonneg_left h9 hp
  replace h10 := mul_le_mul_of_nonneg_left h10 hp
  replace h11 := mul_le_mul_of_nonneg_left h11 hp
  replace h12 := mul_le_mul_of_nonneg_left h12 hp
  replace h13 := mul_le_mul_of_nonneg_left h13 hp
  replace h14 := mul_le_mul_of_nonneg_left h14 hp
  replace h15 := mul_le_mul_of_nonneg_left h15 hp
  grind


theorem unscale {r a b : R} (hp : 0 < r) (h : r*a ≤ r*b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have h' := mul_lt_mul_of_pos_left (show b < a by grind) hp
  grind

theorem all_directions (r : R) (hr : r*r=2) (hp : 0 < r) (i : Nat)
    (hi : i < 8) : BinaryBound r i := by
  have hr' : 0 ≤ r := by grind
  induction i with
  | zero => exact normalized r hr hr'
  | succ i ih =>
    intro X Y Z W P T A B C D E a b c d e f m hA hB hC hD hE ha hb hc hd he hf hm ht
    have rot₀ : Dir r (rot X) (rot Y) i = r*a := by
      rw [dir_step r hr X Y i (by omega), Nat.mod_eq_of_lt hi, ha]
    have mr := mul_le_mul_of_nonneg_left hm hr'
    have mm : 0 ≤ r*m := by grind
    have h := ih (by omega) (rot X) (rot Y) (rot Z) (rot W) (rot P) (rot T)
      (r*A) (r*B) (r*C) (r*D) (r*E) (r*a) (r*b) (r*c) (r*d) (r*e) (r*f) (r*m)
      (rot_arm hr hr' hA) (rot_arm hr hr' hB) (rot_arm hr hr' hC)
      (rot_arm hr hr' hD) (rot_arm hr hr' hE) rot₀
      (rot_cost hr hr' hb) (rot_cost hr hr' hc) (rot_cost hr hr' hd)
      (rot_cost hr hr' he) (rot_cost hr hr' hf) mm (rot_span hr' ht)
    apply unscale hp
    grind

/-- The octagon four-terminal bound for arbitrary coordinates. A through E
    need only dominate the lengths of the five edges of the binary network.
    There is no positivity, embeddedness or genericity condition on the sites. -/
theorem four_site (r : R) (hr : r*r=2) (hp : 0 < r)
    (X Y Z W P T : Site R) (A B C D E a b c d e f m : R)
    (hA : Arm r X P A) (hB : Arm r Y P B) (hC : Arm r Z T C)
    (hD : Arm r T W D) (hE : Arm r P T E)
    (ha : Distance r X Y a) (hb : Distance r X Z b) (hc : Distance r X W c)
    (hd : Distance r Y Z d) (he : Distance r Y W e) (hf : Distance r Z W f)
    (hm : 0 ≤ m) (ht : SpanningLower m a b c d e f) :
    (15+2*r)*m ≤ 21*(A+B+C+D+E) := by
  obtain ⟨i,hi⟩ := ha.2
  exact all_directions r hr hp i.val i.isLt X Y Z W P T A B C D E a b c d e f m
     hA hB hC hD hE hi hb hc hd he hf hm ht

#print axioms four_site

end Four
