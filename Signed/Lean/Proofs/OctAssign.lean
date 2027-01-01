import OctChampion
import MotionRetile

/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

open Oct.Motion Oct.Lattice
variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  {D : Complex V} {s : Finset (Label D)} {o : Label D} {x : V → Vec}
  {m j k : ℕ} {R : ℝ}

theorem Champion.global (w : Champion m j k R D s o x) (r0 : RadiusBound m j R k)
    (a : Minimal m j R k) {C : Complex W} (cnt : Fintype.card W=k)
    (h : Polygon C) (u : vertices C=univ) {t : Finset (Label C)} (c : t.card ≤ m)
    {y : W → Vec} (v : Valid C (dev y)) :
    alpha * charge C t j y ≤ (alpha * charge D s j x) * cost C t y := by
  let b := Fintype.equivFinOfCardEq cnt
  let g := IsoDisk.of_left (D:=C) (p:=dev y) (p':=dev (y ∘ b.symm)) b b.symm
    (fun i _ => b.symm_apply_apply i) (fun i _ => by simp [dev])
  have full : vertices (relabel C b) = univ := by
    rw [vertices_relabel,u,image_univ_of_surjective b.surjective]
  have m' : (t.image g.label).card ≤ m := card_image_le.trans c
  have p := priced r0 a w.strict.le (fun z hz => (w.best z hz).1)
    (g.polygon h) (g.valid v) full m'
  unfold charge cost at p ⊢
  rwa [g.steiner_eq h,g.price_eq h] at p

theorem Champion.uncut (w : Champion m j k R D s o x) (a : Minimal m j R k)
    (r0 : RadiusBound m j R k) {i : Label D} {l u : Finset (Label D)} (b : Split s i l u) :
    cost D s x < cost D l x + cost D u x := by
  have h := w.poly
  have card := w.count
  have v := w.pos.valid h
  have bnd {t : Finset (Label D)} (ct : t.card ≤ m) :=
    w.global r0 a w.labels h w.allV ct v
  have fewer {t : Finset (Label D)} (ct : t.card < m) (tk : 2 ≤ t.card) :
      alpha * charge D t j x < (alpha * charge D s j x) * cost D t x :=
    (a.subprice h v ct).trans_lt
      (mul_lt_mul_of_pos_right (a.squeeze.trans w.strict) (cost_pos h w.pos tk))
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
      (fewer (L.trans_eq card) b.two_left)
      (fewer (U.trans_eq card) b.two_right))
  · have strict := mul_lt_mul_of_pos_left
      (promote h w.pos j ⟨o,w.root⟩ hi) alpha_pos
    exact strict.trans_le (joint.trans (add_le_add (bnd (z.1.trans_eq card))
      (bnd (z.2.1.trans_eq card))))

section Normal
variable {M K J : Type} [Fintype M] [Fintype K] [Fintype J] [DecidableEq M] [DecidableEq K]
  {T : Mesh (Labels M K)} {q : Labels M K → Vec}
  {z : Layout M J K}

def MarkedPeak (m j k : ℕ) (R : ℝ) (T : Mesh (Labels M K)) (q : Labels M K → Vec) :=
  Champion m j k R T.faces (Index.tags T) (T.idx (.inl none)) q

theorem MarkedPeak.size (w : MarkedPeak m j k R T q) : Fintype.card M+1=m :=
  (Index.number T).symm.trans (Champion.count w)

theorem MarkedPeak.rank (a : Scale m j R) (w : MarkedPeak m j k R T z.p)
    (t : z.Regular T) (e : ∑ i, z.l i = 1) :
    k=m ∧ (z.s=0 ∨ z.s=1) ∧ IsEmpty K ∧
    ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral j z.p l ∧
        (∀ i j', i ≠ j' → bottle (T.delta j z.p) i j' = l) ∧
        (∀ i j', i ≠ j' → U.shares i j' → T.delta j z.p i j' = l) ∧
        Positive U.faces (Mesh.placement z.p) ∧
        ∃ F : T.Pt → U.Pt, (∀ i, F (T.atLabel i) = U.atLabel i) ∧
          (∀ x, U.coords z.p (F x) = T.coords z.p x) ∧
          (∀ x y, U.oct z.p (F x) (F y) ≤ T.oct z.p x y) := by
  have eq := w.size
  unfold MarkedPeak at w
  have many : 2 ≤ Fintype.card M := by have := a.first.three; omega
  have arg := z.unit_forward T j alpha t w.pos alpha_pos.le many e w.slack
  suffices (z.s=0 ∨ z.s=1) ∧ IsEmpty K ∧
      Fintype.card (Labels M K) = Fintype.card M + 1 ∧
      ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral j z.p l ∧
        (∀ i j', i ≠ j' → bottle (T.delta j z.p) i j' = l) ∧
        (∀ i j', i ≠ j' → U.shares i j' → T.delta j z.p i j' = l) ∧
        Positive U.faces (Mesh.placement z.p) ∧
        ∃ F : T.Pt → U.Pt, (∀ i, F (T.atLabel i) = U.atLabel i) ∧
          (∀ x, U.coords z.p (F x) = T.coords z.p x) ∧
          (∀ x y, U.oct z.p (F x) (F y) ≤ T.oct z.p x y) by
    obtain ⟨p,empty,ct,other⟩ := this
    exact ⟨w.labels.symm.trans (ct.trans eq),p,empty,other⟩
  apply arg
  intro y pos zero sm bill
  have b := w.best_of (pos.valid T.polygon) zero sm ((Index.bill_eq T y).le.trans bill)
  rw [Index.price_eq,Index.price_eq,← radii_energy,← radii_energy] at b
  exact b

end Normal
end Oct.Extremal
