import OctBottle

/-! Every tree can be generated from a root by attaching one new vertex
per edge. The proof also constructs a tree attaining the threshold cost. -/
set_option autoImplicit false
noncomputable section
namespace Oct.MST
open Finset
variable {α : Type*} {d : α → α → ℝ} {s : Finset α} {a b : α} {t : ℝ}

theorem reach_crosses (p : Reach d t a b) (ha : a ∉ s) (hb : b ∈ s) :
    ∃ x ∉ s, ∃ y ∈ s, d x y ≤ t := by
  unfold Reach at p
  induction p with
  | refl => exact False.elim (ha hb)
  | @tail u v _ h ih =>
    by_cases hu : u ∈ s
    · exact ih hu
    · exact ⟨u,hu,v,hb,h⟩

theorem bottle_positive [Finite α] (hd : ∀ i j, i ≠ j → 0 < d i j) (hab : a ≠ b) :
    0 < bottle d a b := by
  classical
  obtain ⟨x,hx,y,hy,h⟩ := reach_crosses (s:={b}) (reach_at d a b) (by simpa) (by simp)
  exact lt_of_lt_of_le (hd x y (by rintro rfl; contradiction)) h

theorem no_free_loss [Finite α] (hd : ∀ i j, 0 ≤ d i j) (hself : ∀ i, d i i = 0)
    (tri : ∀ i j k, d i k ≤ d i j + d j k)
    (h : bottle d a b = 0) : d a b = 0 := by
  have p := reach_at d a b
  rw [h] at p
  clear h
  unfold Reach at p
  induction p with
  | refl => exact hself a
  | @tail i j _ he ih => exact le_antisymm ((tri a i j).trans (by rw [ih,zero_add]; exact he)) (hd _ _)

variable [DecidableEq α]

inductive TreeCost (d : α → α → ℝ) : Finset α → ℝ → Prop
  | nil : TreeCost d ∅ 0
  | point (a : α) : TreeCost d {a} 0
  | edge {s : Finset α} {x y : α} {w : ℝ} (old : TreeCost d s w)
      (fresh : x ∉ s) (attached : y ∈ s) : TreeCost d (insert x s) (d x y + w)

theorem TreeCost.lower (hd : ∀ x y, 0 ≤ d x y) (symm : ∀ x y, d x y = d y x)
    (T : TreeCost d s t) : mass (bottle d) s ≤ t := by
  induction T with
  | nil => simp
  | point => simp
  | @edge s x y w _ _ h ih =>
    rw [mass_insert (bottle_ultra symm)]
    exact add_le_add ((fee_le _ h x).trans (bottle_edge (hd x y))) ih

theorem prim_cut [Fintype α] (hd : ∀ i j, 0 ≤ d i j)
    (hs : s.Nonempty) (h : s ≠ univ) :
    ∃ x ∉ s, ∃ y ∈ s, fee (bottle d) s x = d x y := by
  let P := (univ \ s) ×ˢ s
  have hP : P.Nonempty := by
    obtain ⟨u,hu,hout⟩ := ssubset_iff_of_subset (subset_univ s) |>.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,h⟩)
    obtain ⟨v,hv⟩ := hs
    exact ⟨(u,v),mem_product.mpr ⟨mem_sdiff.mpr ⟨hu,hout⟩,hv⟩⟩
  obtain ⟨⟨x,y⟩,hp,hmin⟩ := P.exists_min_image (fun p => d p.1 p.2) hP
  obtain ⟨h₀,hy⟩ := mem_product.mp hp
  have hx : x ∉ s := (mem_sdiff.mp h₀).2
  refine ⟨x,hx,y,hy,le_antisymm ((fee_le _ hy x).trans (bottle_edge (hd _ _))) ?_⟩
  obtain ⟨u,hu,e⟩ := fee_eq (bottle d) hs x
  obtain ⟨v,hv,w,hw,f⟩ := reach_crosses (reach_at d x u) hx hu
  rw [e]
  exact (hmin (v,w) (mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ v,hv⟩,hw⟩)).trans f

theorem prim_attains [Fintype α] (hd : ∀ x y, 0 ≤ d x y)
    (symm : ∀ x y, d x y = d y x) :
    TreeCost d univ (mass (bottle d) univ) := by
  classical
  cases isEmpty_or_nonempty α with
  | inl he =>
    have h : (univ : Finset α) = ∅ := by
      ext v; exact isEmptyElim v
    rw [h,mass_empty]
    exact .nil
  | inr he =>
    obtain ⟨z⟩ := he
    let P := (univ : Finset α).powerset.filter
      (fun s => s.Nonempty ∧ TreeCost d s (mass (bottle d) s))
    have hm : ∀ u : Finset α, u ∈ P ↔ u.Nonempty ∧ TreeCost d u (mass (bottle d) u) := by
      intro u; simp [P]
    have hz : {z} ∈ P := (hm _).mpr ⟨singleton_nonempty _,by rw [mass_single]; exact .point _⟩
    obtain ⟨u,hu,hmax⟩ := P.exists_max_image card ⟨{z},hz⟩
    obtain ⟨hs,T⟩ := (hm _).mp hu
    by_cases e : u = univ
    · exact e ▸ T
    obtain ⟨x,hx,y,hy,hyx⟩ := prim_cut hd hs e
    have hr : insert x u ∈ P := by
      apply (hm _).mpr
      refine ⟨insert_nonempty _ _,?_⟩
      rw [mass_insert (bottle_ultra symm),hyx]
      exact T.edge hx hy
    exact False.elim ((not_lt_of_ge (hmax _ hr)) (card_lt_card (ssubset_insert hx)))

theorem prim_minimum [Fintype α] (hd : ∀ x y, 0 ≤ d x y)
    (symm : ∀ x y, d x y = d y x) :
    IsLeast {u : ℝ | TreeCost d univ u} (mass (bottle d) univ) :=
  ⟨prim_attains hd symm,fun _ h => TreeCost.lower hd symm h⟩

end Oct.MST
