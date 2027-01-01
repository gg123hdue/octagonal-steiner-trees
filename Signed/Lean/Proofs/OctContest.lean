import OctAttempt

/-! The extremal diagram at a nearby threshold. The lexicographic
objective and compact domain are the same as for the main inequality. -/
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

section
variable {D : Complex (Fin k)} {s : Finset (Label D)} {x : Fin k → Vec} {r : ℝ}
theorem closed
    (h : Polygon D) (v : Valid D (dev x)) (u : vertices D=univ) (c : s.card=m)
    (b : R * cost D s x < alpha * charge D s j x) : Centred D s x := by
  obtain ⟨B,g,pos,_⟩ := a.replace h v (size_full u) ((unfold_bad a.posR).mpr ⟨s,c.le,b⟩)
  have f := g.boundary.same
  have d : (s.image (rename f)).card = m := (card_image_of_injective _ (rename_inj f)).trans c
  have z := a.radius g.disk pos (f.symm.trans u) d (by rw [same_cost g,same_charge g];exact b)
  intro i hi o ho
  rw [← same_cost g s]
  exact z i (f ▸ hi) _ (mem_image_of_mem _ ho)

theorem score
    (h : Polygon D) (v : Valid D (dev x)) (u : vertices D=univ) (c : s.card=m)
    (b : R * cost D s x < alpha * charge D s j x) :
    ∃ w ∈ scores (Fin k) m j, w.1 = alpha * charge D s j x / cost D s x := by
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < s.card from
    by have := a.base.three; omega)
  exact normalized h v u c ho (a.closed h v u c b) (a.pos h b) j

theorem best :
    ∃ (D : Complex (Fin k)) (s : Finset (Label D)) (o : Label D) (x : Fin k → Vec),
      Winner D s o m j x ∧ R < alpha * charge D s j x := by
  obtain ⟨C,t,y,h,v,u,c,b⟩ := a.full
  obtain ⟨w,hw,e⟩ := a.score h v u c b
  obtain ⟨D,s,o,x,win,l⟩ := winner hw
  rw [e] at l
  exact ⟨D,s,o,x,win,((lt_div_iff₀ (a.pos h b)).mpr b).trans_le l⟩

theorem priced
    (rR : R ≤ r) (bd : ∀ w ∈ scores (Fin k) m j, w.1 ≤ r)
    (h : Polygon D) (v : Valid D (dev x)) (u : vertices D=univ) (c : s.card ≤ m) :
    alpha * charge D s j x ≤ r * cost D s x := by
  by_contra! lt
  have b := (mul_le_mul_of_nonneg_right rR (nonneg h _ _)).trans_lt lt
  have ct := a.all_marks h v c b
  obtain ⟨w,hw,e⟩ := a.score h v u ct b
  have lo := bd _ hw
  rw [e] at lo
  exact (not_le.mpr lt) ((div_le_iff₀ (a.pos h b)).mp lo)

theorem exists_peak :
    ∃ (D : Complex (Fin k)) (s : Finset (Label D)) (o : Label D) (x : Fin k → Vec),
      Peak D s o m j R x := by
  obtain ⟨D,s,o,x,w,b⟩ := a.best
  obtain ⟨h,u,c,ho⟩ := w.nice
  obtain ⟨⟨⟨_,v⟩,c1⟩,e⟩ := w.fit
  change Valid D (dev x) at v
  change cost D s x ≤ 1 at c1
  change x o.val=0 at e
  have Rp := a.posR
  have b' := (mul_le_of_le_one_right Rp.le c1).trans_lt b
  have ce : cost D s x=1 := by
    have upper := a.priced b.le (fun z hz => (w.best z hz).1) h v u c.le
    refine le_antisymm c1 (le_of_not_gt fun lt => ?_)
    exact (not_le.mpr (mul_lt_of_lt_one_right (Rp.trans b) lt)) upper
  have sl : ‖x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [← dist_zero_right, ← e, ← ce]
    exact a.closed h v u c b' i (by rw [u];simp) o ho
  obtain ⟨B,g,p,_⟩ := a.replace h v (size_full u) ((unfold_bad a.posR).mpr ⟨s,c.le,b'⟩)
  exact ⟨B,_,_,x,⟨w.replace g p,by rw [same_charge g]; exact b,
    (same_cost g _).trans ce,sl,p⟩⟩

end

section
variable {W : Type} [DecidableEq W] [Fintype W] [Fintype V] {o : Label D}

theorem global (w : Champion m j k R D s o x)
    {C : Complex W} (cnt : Fintype.card W=k)
    (h : Polygon C) (u : vertices C=univ) {t : Finset (Label C)} (c : t.card ≤ m)
    {y : W → Vec} (v : Valid C (dev y)) :
    alpha * charge C t j y ≤ (alpha * charge D s j x) * cost C t y := by
  let b := Fintype.equivFinOfCardEq cnt
  let g := IsoDisk.of_left (D:=C) (p:=dev y) (p':=dev (y ∘ b.symm)) b b.symm
    (fun i _ => b.symm_apply_apply i) (fun i _ => by simp [dev])
  have full : vertices (relabel C b) = univ := by
    rw [vertices_relabel,u,image_univ_of_surjective b.surjective]
  have m' : (t.image g.label).card ≤ m := card_image_le.trans c
  have p := a.priced w.strict.le (fun z hz => (w.best z hz).1)
    (g.polygon h) (g.valid v) full m'
  unfold charge cost at p ⊢
  rwa [g.steiner_eq h,g.price_eq h] at p

theorem uncut (w : Champion m j k R D s o x)
    {i : Label D} {l u : Finset (Label D)} (b : Split s i l u) :
    cost D s x < cost D l x + cost D u x := by
  have h := w.poly
  have card := w.count
  have v := w.pos.valid h
  have bnd {t : Finset (Label D)} (ct : t.card ≤ m) :=
    a.global w w.labels h w.allV ct v
  have fewer {t : Finset (Label D)} (ct : t.card < m) (tk : 2 ≤ t.card) :
      alpha * charge D t j x < (alpha * charge D s j x) * cost D t x :=
    (a.subprice h v ct).trans_lt
      (mul_lt_mul_of_pos_right w.strict (cost_pos h w.pos tk))
  have z := b.sizes
  have joint : alpha * charge D (insert i s) j x ≤
      alpha * charge D l j x + alpha * charge D u j x := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (b.bill (charge_ultra h j x)) alpha_pos.le
  have p := (a.posR).trans w.strict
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


end
end Attempt
end Oct.Margin
