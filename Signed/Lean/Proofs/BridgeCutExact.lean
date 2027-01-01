import BridgeCutAlign
/-! Exact prices and cardinalities of the two components in the original disk. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

open Finset
variable {P : Part A M}

theorem Front.weight_pos (f : Front T A a p t l g x u P) (pos : 0 < l u.key) :
    0 < P.weight :=
  (pos.trans_eq f.length.symm).trans_le
    (single_le_sum (f:=P.len) (fun i _ => (f.arms i).1) (mem_univ P.start))

theorem Front.name_card (f : Front T A a p t l g x u P) (away : m ∉ u.owners) :
    (insert m P.names).card = Fintype.card (Option P.I) := by
  rw [←P.pin_image m,card_image_of_injective _ (f.pin_injective away),card_univ]

variable [Fintype M] [Fintype J] (h : Frozen T A a p t l g)
include h

theorem Frozen.cut_bound (f : Front T A a p t l g x u P) (touch : touches A p g m x) :
    cost A.faces ((insert m P.names).image (A.idx ∘ a)) p ≤ P.weight := by
  rw [←P.pin_image m]
  refine P.tree.cost_le (P.align m g) (A.polygon.travel (dev p)) _ ?_ P.len
    (fun e => ((f.aligned touch e).charge h.lo h.hi (P.tree.unit e)).le)
  intro y hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact ⟨leaf i,(P.align_leaf m g i).trans (h.toFixed.placed _)⟩

theorem Frozen.cut_exact (level : 1 ≤ alpha * plain A.faces (anchors A a) p)
    (b : Glued T τ u w) (outside : m ∈ w.owners)
    (touch : touches A p g m w.root) (f : Front T A a p t l g w.root u P) :
    cutPrice A p a (insert m P.names) = P.weight ∧
    cost A.faces ((insert m P.names).image (A.idx ∘ a)) p = P.weight := by
  have whole := (h.cut_share level b outside touch).1
  have attach := f.residue (insert m P.names) (subset_insert _ _)
  rw [insert_union,union_eq_right.mpr f.belongs,whole] at attach
  have low : P.weight ≤ cutPrice A p a (insert m P.names) := by linarith only [attach]
  have safe : cutPrice A p a (insert m P.names) ≤
      cost A.faces ((insert m P.names).image (A.idx ∘ a)) p :=
    Oct.marked_disk A.polygon h.valid _
  have up := h.cut_bound f touch
  exact ⟨(safe.trans up).antisymm low,up.antisymm (low.trans safe)⟩

theorem Frozen.cut_large (level : 1 ≤ alpha * plain A.faces (anchors A a) p)
    (b : Glued T τ u w) (outside : m ∈ w.owners)
    (touch : touches A p g m w.root) (f : Front T A a p t l g w.root u P)
    (pos : 0 < l u.key) : 5 ≤ Fintype.card P.I := by
  have away : m ∉ u.owners := fun here => b.exclusive (Limb.in_owners.mp outside)
    (Limb.in_owners.mp here)
  let S := (insert m P.names).image (A.idx ∘ a)
  obtain ⟨exactly,price⟩ := h.cut_exact level b outside touch f
  change alpha * plain A.faces S p = P.weight at exactly
  change cost A.faces S p = P.weight at price
  by_contra! small
  have count : S.card ≤ 5 := by
    apply card_image_le.trans
    rw [f.name_card away,Fintype.card_option]
    omega
  obtain ⟨β,above,below⟩ := Oct.Margin.five
  have positive := pos_of_mul_pos_right ((f.weight_pos pos).trans_eq exactly.symm) alpha_pos.le
  exact (not_lt.mpr ((below A.polygon h.valid count).trans_eq (price.trans exactly.symm)))
    (mul_lt_mul_of_pos_right above positive)

omit h [Fintype J] in
theorem Front.cut_smaller (f : Front T A a p t l g x u P) (away : m ∉ u.owners)
    (missed : ∃ i, i ≠ m ∧ i ∉ u.owners) : Fintype.card P.I < Fintype.card M := by
  obtain ⟨i,ne,out⟩ := missed
  have proper : insert m P.names ⊂ univ := by
    refine ⟨subset_univ _,?_⟩
    intro all
    exact out (f.belongs ((mem_insert.mp (all (mem_univ i))).resolve_left ne))
  have bound := card_lt_card proper
  rw [f.name_card away,card_univ,Fintype.card_option,Fintype.card_option] at bound
  omega

end Oct.Bridge.Rooted
