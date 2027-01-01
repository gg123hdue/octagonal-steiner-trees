import OctObstruction
import OctCompact
import MarkedExtract
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {i o : Label D} {m j k : ℕ} {R r : ℝ}


theorem Scale.ratio (a : Scale m j R) : 0 ≤ alpha/R ∧ (alpha/R) * kappa j ≤ 1 := by
  have z := scale_pos a.large
  refine ⟨div_nonneg alpha_pos.le z.le,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ z,one_mul]
  exact (mul_le_of_le_one_left (kappa_pos j).le alpha_lt_one.le).trans a.squeeze.le

theorem Minimal.nosmall (a : Minimal m j R k) (c : (vertices D).card=k) :
    ¬ Smaller D (dev x) (Rounded.ofPlane j) (alpha/R) m := by
  rintro ⟨B,g,lt,b⟩
  obtain ⟨h,v⟩ := g.polygon b a.ratio.1 (rounded_scalar j a.ratio.1 a.ratio.2)
  exact a.earlier _ (lt.trans_eq c) ⟨V,_,B,x,h,v,rfl,b⟩

theorem Minimal.replace (a : Minimal m j R k) (h : Polygon D)
    (v : Valid D (dev x)) (c : (vertices D).card=k) (b : Bad m j R D x) :
    ∃ B, SameDisk D B (dev x) ∧ Positive B (dev x) ∧ Bad m j R B x :=
  minimal_positive (rail_rounded j) a.ratio.1 h v b (a.nosmall c)

theorem asPoint_injective (D : Complex V) : Function.Injective (asPoint D) := by
  intro a b e
  have e' := congrArg (fun w : Point D => w.val a.val) e
  by_contra dif
  have dif' : a.val ≠ b.val := fun eq => dif (Subtype.ext eq)
  simp [asPoint,dirac,dif'] at e'

theorem positive_dist (h : Polygon D) (pos : Positive D (dev x))
    (a b : Label D) (hne : a ≠ b) : 0 < labelDist D (dev x) a b := by
  refine lt_of_le_of_ne ((h.travel _).nn _ _) ?_
  exact fun e => hne (asPoint_injective _ ((h.dist_zero pos _ _).mp e.symm))

theorem comparison_dist (h : Polygon D) (j : ℕ) (x : V → Vec) (a b : Label D) :
    labelDist D (dev x) a b ≤ wire D (dev x) (Rounded.ofPlane j) a b := by
  let z := develop D (dev x)
  let f := Rounded.ofPlane j ∘ z
  have c := ((joined h x a b).changeDev f).rescale z zero_lt_one (fun i t => by
      simp only [one_mul,f,Function.comp_apply,Plane.dist_def,Rounded.dist_def]
      exact N_le_G _ _)
  rw [one_mul] at c
  exact c

theorem positive_charge (h : Polygon D) (pos : Positive D (dev x)) (j : ℕ)
    (a b : Label D) (hne : a ≠ b) :
    0 < bottle (wire D (dev x) (Rounded.ofPlane j)) a b :=
  bottle_positive (fun i t ne => (positive_dist h pos i t ne).trans_le
    (comparison_dist h j x i t)) hne

theorem charge_ultra (h : Polygon D) (j : ℕ) (x : V → Vec) :
    Ultra (bottle (wire D (dev x) (Rounded.ofPlane j))) :=
  bottle_ultra (h.wire_sym _ _)

theorem promote (h : Polygon D) (pos : Positive D (dev x)) (j : ℕ)
    (ne : s.Nonempty) (hi : i ∉ s) :
    charge D s j x < charge D (insert i s) j x :=
  mark_strict (charge_ultra h j x) ne (fun b hb =>
    positive_charge h pos j i b (fun e => hi (e.symm ▸ hb)))

theorem cost_pos (h : Polygon D) (pos : Positive D (dev x)) (hs : 2 ≤ s.card) :
    0 < cost D s x := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hs
  exact (positive_dist h pos a b ne).trans_le (diameter h x ha hb)

theorem Scale.pos (a : Scale m j R) (h : Polygon D)
    (b : R * cost D s x < alpha * charge D s j x) : 0 < cost D s x :=
  positive_plain h x (pos_of_mul_pos_right ((nonneg h _ _).trans_lt (a.implies h b)) alpha_pos.le)

theorem Minimal.count (a : Minimal m j R k) : m ≤ k := by
  obtain ⟨W,_,C,y,h,v,c,b⟩ := a.exists_bad
  obtain ⟨t,le,lt⟩ := (bad_unfold a.large).mp b
  rw [← a.all_marks h v le lt,← c]
  simpa only [Label,Fintype.card_coe] using card_le_univ t

theorem Minimal.full (a : Minimal m j R k) :
    ∃ (D : Complex (Fin k)) (s : Finset (Label D)) (x : Fin k → Vec),
      Polygon D ∧ Valid D (dev x) ∧ vertices D=univ ∧ s.card=m ∧
      R * cost D s x < alpha * charge D s j x := by
  obtain ⟨W,_,C,y,h,v,c,b⟩ := a.exists_bad
  obtain ⟨t,le,lt⟩ := (bad_unfold a.large).mp b
  have k3 := a.first.three.trans a.count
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

end Oct.Extremal
