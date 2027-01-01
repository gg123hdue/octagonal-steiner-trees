import OctContact

/-! An attained limit at the first possible count is irreducible,
so its exact six-point alternative is forced. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Margin
open Oct.Marked Oct.MST Oct.Smooth Oct.Motion
open Oct.Extremal Oct.Extremal.Numbering Finset Filter
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {m k j : ℕ} {R : ℝ}


open Oct.Bridge.Rooted (Optimum Source Limit)

namespace EqualityMesh
variable {U : DiskAt m} {p : CoordAt m} {A : Flow m} {s : ℝ} {d : Lengths m}
    {home : Option (Fin (m-1)) ≃ Label U.faces} (h : EqualityMesh U p A s d home)
include h

theorem uncut : Clear U.faces univ p := by
  intro i l u k
  have many := h.four
  have price_pos : 0 < plain U.faces univ p := by
    rw [h.price]
    exact sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  obtain ⟨b,hb,w⟩ := h.first.uniform
  have g := U.polygon
  have v := h.pos.valid g
  obtain ⟨L,H⟩ := k.sizes.2.2 (mem_univ _)
  rw [label_total U (by omega)] at L H
  have joint : plain U.faces univ p ≤ plain U.faces l p + plain U.faces u p := by
    have e := k.bill (plain_ultra g p)
    rw [insert_eq_of_mem (mem_univ _)] at e
    exact e
  rw [h.equal]
  refine (mul_lt_mul_of_pos_right hb price_pos).trans_le ?_
  refine (mul_le_mul_of_nonneg_left joint (alpha_pos.trans hb).le).trans ?_
  rw [mul_add]
  exact add_le_add (w g v L) (w g v H)

theorem lower : ¬Violation U.faces (dev p) id alpha (Fintype.card (Fin (m-1))) := by
  rintro ⟨B,_,k⟩
  exact (Oct.marked_disk U.polygon (h.pos.valid U.polygon) B).not_gt k

theorem optimal : Optimum U p := by
  apply Bridge.Rooted.Optimum.of_valid
  intro y v
  have g : alpha * plain U.faces univ y ≤ cost U.faces univ y :=
    Oct.marked_disk U.polygon v univ
  rw [h.equal,mul_comm alpha,mul_assoc]
  exact mul_le_mul_of_nonneg_left g (plain_nn U.polygon univ p)

theorem source :
    ∃ lift, Source A U p home lift 0 s d := by
  obtain ⟨D⟩ := h.drawing
  have full : univ.image home.toEmbedding = univ :=
    image_univ_of_surjective home.surjective
  have many : 3 ≤ Fintype.card (Fin (m-1)) := by
    rw [Fintype.card_fin];have := h.four;omega
  have bound : 0 ≤ s ∧ s ≤ 1 := by rcases h.pure with e|e <;> simp [e]
  have weak := Limit.of_drawing D h.pos bound.1 bound.2 h.nonneg
    (by rw [full,h.exact_cost]) (by rw [full];exact h.uncut)
  obtain ⟨pos,inside,st⟩ := weak.regular ((by decide : 2 ≤ 3).trans many)
    (by rw [full,←h.exact_cost];exact h.equal.le)
  exact ⟨D.lift,h.pure,many,pos,⟨h.pos,weak.labels,inside,weak.placed,st⟩,
    h.unit,h.exact_cost.ge,h.lower,h.optimal⟩


theorem count : m=6 := by
  obtain ⟨x,g⟩ := h.source
  have e := (g.equality h.equal.le).1
  rw [Fintype.card_fin] at e
  have := h.four
  omega

end EqualityMesh

theorem First.six (b : First m) : m = 6 := by
  obtain ⟨_,_,_,_,u⟩ := Converging.extract b
  obtain ⟨_,_,_,_,_,h⟩ := u.to_unit
  exact h.count

theorem five : Gap 5 := by
  by_contra bad
  obtain ⟨m,hm,h⟩ := first bad
  have := h.six
  omega

end Oct.Margin
