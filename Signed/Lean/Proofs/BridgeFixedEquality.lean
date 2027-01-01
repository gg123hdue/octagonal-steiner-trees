import BridgeFixedNear
import OctSeparation
/-! Global sharpness consequences for the compact fixed-type domain. Positive six-mark equality permits arbitrary auxiliary labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

open Oct.Extremal (plain Clear plain_ultra)
open Oct.Arbor (anchors markedHome chosen home_eq)
open Finset

variable [Fintype M] [Fintype J]

theorem Frozen.bound (h : Frozen A T a p s l lift) :
    alpha * plain T.faces (anchors T a) p ≤ 1 :=
  (Oct.marked_disk T.polygon h.valid _).trans h.cost_le

theorem Frozen.equality (h : Frozen A T a p s l lift)
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p) :
    cost T.faces (anchors T a) p = 1 ∧ alpha * plain T.faces (anchors T a) p = 1 :=
  ⟨h.cost_le.antisymm (level.trans (Oct.marked_disk T.polygon h.valid _)), h.bound.antisymm level⟩

omit [Fintype M] [Fintype J] in
theorem fixed_auxiliary {S : Finset (Label T.faces)}
    (pos : Positive T.faces (dev p)) (ne : S.Nonempty) {i : Label T.faces} (out : i ∉ S) :
    plain T.faces S p < plain T.faces (insert i S) p := by
  apply MST.mark_strict (plain_ultra T.polygon p) ne
  intro j hj
  refine MST.bottle_positive ?_ (by rintro rfl;exact out hj)
  intro x y diff
  apply (T.polygon.travel (dev p)).nn (asPoint T.faces x) (asPoint T.faces y) |>.lt_of_ne
  intro eq
  have same := (T.polygon.dist_zero pos _ _).mp eq.symm
  have same' : T.atLabel x.val = T.atLabel y.val := same
  exact diff (Subtype.ext (T.at_inj same'))

omit [Fintype M] [Fintype J] in
theorem fixed_clear_six {S : Finset (Label T.faces)} (pos : Positive T.faces (dev p))
    (small : S.card ≤ 6) (high : 0 < alpha * plain T.faces S p)
    (eq : cost T.faces S p ≤ alpha * plain T.faces S p) : Clear T.faces S p := by
  intro i L U k
  have c := T.polygon
  have v := pos.valid c
  have joint := k.bill (plain_ultra c p)
  by_cases marked : i ∈ S
  · obtain ⟨b,hb,low⟩ := Oct.Margin.five
    obtain ⟨left,right⟩ := k.sizes.2.2 marked
    rw [insert_eq_of_mem marked] at joint
    have costPos := pos_of_mul_pos_right high alpha_pos.le
    refine eq.trans_lt ((mul_lt_mul_of_pos_right hb costPos).trans_le ?_)
    refine (mul_le_mul_of_nonneg_left joint (alpha_pos.trans hb).le).trans ?_
    rw [mul_add]
    exact add_le_add (low c v (show L.card ≤ 5 by omega)) (low c v (show U.card ≤ 5 by omega))
  have ne : S.Nonempty := by
    by_contra! empty
    simp [empty,plain,MST.price] at high
  have bigger := fixed_auxiliary pos ne marked
  refine eq.trans_lt ((mul_lt_mul_of_pos_left (bigger.trans_le joint) alpha_pos).trans_le ?_)
  rw [mul_add]
  exact add_le_add (Oct.marked_disk c v L) (Oct.marked_disk c v U)

theorem Frozen.clear_six (h : Frozen A T a p s l lift)
    (small : Fintype.card M ≤ 5) (pos : Positive T.faces (dev p))
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p) :
    Clear T.faces (anchors T a) p := by
  refine fixed_clear_six pos ?_ (zero_lt_one.trans_le level) (h.cost_le.trans level)
  rw [←home_eq,card_image_of_injective _ (markedHome T a).injective,card_univ,Fintype.card_option]
  omega

variable [Fintype V] {ι : Type*} {F : Filter ι}
  {w : FixedState M J T} {z : ι → FixedState M J T}

theorem fixed_recovery_six (h : w ∈ states A T a)
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (pos : Positive T.faces (dev w.1))
    (level : 1 ≤ alpha * plain T.faces (anchors T a) w.1)
    (hz : Tendsto z F (𝓝 w)) (ok : ∀ᶠ i in F, z i ∈ states A T a) :
    ∀ᶠ i in F, Live A T (z i).1 (z i).2.1.1 (z i).2.2 :=
  fixed_recovery h many pos (h.equality level).1.ge (h.clear_six small pos level) level hz ok

variable {K : Type} [DecidableEq M] [DecidableEq K] [Fintype K]
  {U : Motion.Mesh (Motion.Labels M K)}
  {q : FixedState M J U} {r : ι → FixedState M J U}

theorem fixed_layout_six (h : q ∈ states A U (chosen M K))
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (pos : Positive U.faces (dev q.1))
    (level : 1 ≤ alpha * plain U.faces (anchors U (chosen M K)) q.1)
    (slack : ∀ i, sqLen (q.1 i) < 4)
    (hz : Tendsto r F (𝓝 q)) (ok : ∀ᶠ i in F, r i ∈ states A U (chosen M K)) :
    ∀ᶠ i in F, ∃ x : Motion.Layout M J K, x.T=A ∧ x.p=(r i).1 ∧
      x.l=(r i).2.1.1 ∧ x.s=(r i).2.1.2 ∧ (∑ e, x.l e) = 1 ∧
      Positive U.faces (dev x.p) ∧ (∀ v, sqLen (x.p v) < 4) ∧ Nonempty (x.Regular U) :=
  fixed_layout_near h many pos (h.equality level).1.ge (h.clear_six small pos level)
    level slack hz ok

end Oct.Bridge.Rooted
