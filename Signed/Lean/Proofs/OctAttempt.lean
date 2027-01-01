import OctMargin

/-! The threshold need only be positive. Proper subsets have a uniform
margin and a contracted cross cannot meet the comparison threshold. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Margin
open Oct.Marked Oct.MST Oct.Smooth Oct.Motion
open Oct.Extremal Oct.Extremal.Numbering Finset Filter
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {m k j : ℕ} {R : ℝ}


namespace Attempt
variable (a : Attempt m j R k)
include a

theorem ratio : 0 ≤ alpha/R ∧ (alpha/R) * kappa j ≤ 1 := by
  refine ⟨div_nonneg alpha_pos.le a.posR.le,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ a.posR,one_mul]
  exact a.room.trans (mul_le_of_le_one_left a.posR.le (by norm_num))

theorem all_marks (h : Polygon D) (v : Valid D (dev x)) (hs : s.card ≤ m)
    (b : R * cost D s x < alpha * charge D s j x) : s.card=m :=
  hs.eq_or_lt.resolve_right (fun lt => (not_le.mpr b) (a.subprice h v lt))

theorem pos (h : Polygon D) (b : R * cost D s x < alpha * charge D s j x) :
    0 < cost D s x := by
  have p := (mul_nonneg a.posR.le (nonneg h s x)).trans_lt b
  have p' := (pos_of_mul_pos_right p alpha_pos.le).trans_le (bounds h s j x).2
  exact positive_plain h x (pos_of_mul_pos_right p' (kappa_pos j).le)

theorem nosmall (c : (vertices D).card=k) :
    ¬ Smaller D (dev x) (Rounded.ofPlane j) (alpha/R) m := by
  rintro ⟨B,g,lt,b⟩
  obtain ⟨h,v⟩ := g.polygon b a.ratio.1 (rounded_scalar j a.ratio.1 a.ratio.2)
  exact a.earlier _ (lt.trans_eq c) ⟨V,_,B,x,h,v,rfl,b⟩

theorem replace (h : Polygon D)
    (v : Valid D (dev x)) (c : (vertices D).card=k) (b : Bad m j R D x) :
    ∃ B, SameDisk D B (dev x) ∧ Positive B (dev x) ∧ Bad m j R B x :=
  minimal_positive (rail_rounded j) a.ratio.1 h v b (a.nosmall c)

theorem count : m ≤ k := by
  obtain ⟨W,_,C,y,h,v,c,b⟩ := a.exists_bad
  obtain ⟨t,le,lt⟩ := (unfold_bad a.posR).mp b
  rw [← a.all_marks h v le lt,← c]
  simpa only [Label,Fintype.card_coe] using card_le_univ t

theorem full :
    ∃ (D : Complex (Fin k)) (s : Finset (Label D)) (x : Fin k → Vec),
      Polygon D ∧ Valid D (dev x) ∧ vertices D=univ ∧ s.card=m ∧
      R * cost D s x < alpha * charge D s j x := by
  obtain ⟨W,_,C,y,h,v,c,b⟩ := a.exists_bad
  obtain ⟨t,le,lt⟩ := (unfold_bad a.posR).mp b
  have k3 := a.base.three.trans a.count
  let _ : NeZero k := ⟨by omega⟩
  have nr : Fintype.card (Label C) = k := by simpa only [Label,Fintype.card_coe] using c
  obtain ⟨D,p,e,allV,_⟩ := relabel_full C (dev y) (Fintype.equivFinOfCardEq nr)
  refine ⟨D,t.image e.label,fun i => (p i).pt,e.polygon h,?_,allV,?_,?_⟩
  · exact e.valid v
  · rw [card_image_of_injective _ e.lab_inj]
    exact a.all_marks h v le lt
  · change R * markedS D p _ < alpha * price (wire D p (Rounded.ofPlane j)) _
    rw [e.steiner_eq h,e.price_eq h]
    exact lt

theorem radius : RadiusBound m j R k := by
  intro D s x h v e c b
  exact marked_radius h v (rail_rounded j) a.ratio.1 c.le ((test a.posR).mpr b)
    (a.nosmall (size_full e))

end Attempt
end Oct.Margin
