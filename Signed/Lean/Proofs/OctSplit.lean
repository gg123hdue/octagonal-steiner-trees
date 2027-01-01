import OctPeak
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical


section Cut
variable {I : Type*} [DecidableEq I] {s l r : Finset I} {i : I}

structure Split (s : Finset I) (i : I) (l r : Finset I) : Prop where
  join : l ∪ r = insert i s
  joint : l ∩ r = {i}
  two_left : 2 ≤ l.card
  two_right : 2 ≤ r.card

theorem Split.in_both (a : Split s i l r) : i ∈ l ∧ i ∈ r :=
  mem_inter.mp (by rw [a.joint];simp)

theorem Split.sizes (a : Split s i l r) :
    l.card ≤ s.card ∧ r.card ≤ s.card ∧
      (i ∈ s → l.card < s.card ∧ r.card < s.card) := by
  have ca := card_union_add_card_inter l r
  rw [a.join,a.joint,card_singleton] at ca
  have x := a.two_left
  have y := a.two_right
  by_cases hi : i ∈ s
  · rw [insert_eq_of_mem hi] at ca; omega
  · rw [card_insert_of_notMem hi] at ca
    exact ⟨by omega,by omega, fun hm => (hi hm).elim⟩

theorem Split.bill {p : I → I → ℝ} (a : Split s i l r) (h : Ultra p) :
    mass p (insert i s) ≤ mass p l + mass p r := by
  rw [← a.join]
  exact split_le h a.in_both.1 a.in_both.2

end Cut
variable {m j k : ℕ} {R r : ℝ} {D B : Complex (Fin k)}
    {s t : Finset (Label D)} {x y : Fin k → Vec} {o i : Label D}


theorem Peak.uncut (w : Peak D s o m j R x) (a : Minimal m j R k)
    (r0 : RadiusBound m j R k) {l u : Finset (Label D)} (b : Split s i l u) :
    cost D s x < cost D l x + cost D u x := by
  have h := w.nice.1
  have card := w.nice.2.2.1
  have z := b.sizes
  have joint : alpha * charge D (insert i s) j x ≤
      alpha * charge D l j x + alpha * charge D u j x := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (b.bill (charge_ultra h j x)) alpha_pos.le
  have p := (scale_pos a.large).trans w.strict
  refine lt_of_mul_lt_mul_left ?_ p.le
  rw [w.unit,mul_one,mul_add]
  by_cases hi : i ∈ s
  · obtain ⟨L,U⟩ := z.2.2 hi
    rw [insert_eq_of_mem hi] at joint
    exact joint.trans_lt (add_lt_add
      (w.fewer a (L.trans_eq card) b.two_left)
      (w.fewer a (U.trans_eq card) b.two_right))
  · have strict := mul_lt_mul_of_pos_left
      (promote h w.positive j ⟨o,w.nice.2.2.2⟩ hi) alpha_pos
    exact strict.trans_le (joint.trans (add_le_add (w.sub a r0 (z.1.trans_eq card))
      (w.sub a r0 (z.2.1.trans_eq card))))

section Original
variable {V : Type} [DecidableEq V] {D : Complex V} {s l u : Finset (Label D)}
  {i : Label D} {x : V → Vec}

theorem Least.split_bound (a : Least m) (h : Polygon D) (v : Valid D (dev x))
    (c : s.card=m) (hi : i ∈ s) (b : Split s i l u) :
    alpha * plain D s x ≤ cost D l x + cost D u x := by
  obtain ⟨L,U⟩ := b.sizes.2.2 hi
  have joint := b.bill (plain_ultra h x)
  rw [insert_eq_of_mem hi] at joint
  refine (mul_le_mul_of_nonneg_left joint alpha_pos.le).trans ?_
  rw [mul_add]
  exact add_le_add (a.smaller h v (L.trans_eq c)) (a.smaller h v (U.trans_eq c))

theorem Least.uncut (a : Least m) (h : Polygon D) (v : Valid D (dev x)) (c : s.card=m)
    (bad : cost D s x < alpha * plain D s x) (hi : i ∈ s) (b : Split s i l u) :
    cost D s x < cost D l x + cost D u x :=
  bad.trans_le (a.split_bound h v c hi b)

end Original
end Oct.Extremal
