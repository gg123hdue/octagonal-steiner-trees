import BridgeCutCost
/-! A positive cut at a marked cluster separates exact subnetworks in the same ambient bottleneck array. -/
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

def touches (A : Motion.Mesh V) (p : V → XY) (g : Node M J → A.Pt)
    (m : Option M) (x : Node M J) : Prop := A.oct p (g x) (g (leaf m)) = 0

def separated (A : Motion.Mesh V) (p : V → XY) (g : Node M J → A.Pt) :=
  ∀ i k, i ≠ k → 0 < A.oct p (g (leaf i)) (g (leaf k))

variable [Fintype M] [Fintype J]

theorem Frozen.jump (h : Frozen T A a p t l g) (b : Across T e x y) :
    A.oct p (g x) (g y) = l e := by
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [A.oct_symm,h.distance]
  · exact h.distance e

theorem Frozen.out_debit (h : Frozen T A a p t l g) (b : Track T τ x u)
    (at_m : touches A p g m x) : A.oct p (g u.root) (g (leaf m)) = l u.key := by
  unfold touches at at_m
  have q := A.oct_triangle p (g u.root) (g x) (g (leaf m))
  have r := A.oct_triangle p (g u.root) (g (leaf m)) (g x)
  rw [h.jump b.link,at_m,add_zero] at q
  rw [h.jump b.link,A.oct_symm p _ (g x),at_m,add_zero] at r
  exact q.antisymm r

variable (h : Frozen T A a p t l g)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) p)
include h level

theorem Frozen.cut_share (b : Glued T τ u w) (outside : m ∈ w.owners)
    (at_m : touches A p g m w.root) :
    cutPrice A p a (insert m u.owners) = u.toll l ∧
    cutPrice A p a w.owners = w.inside l ∧
    ∀ i ∈ u.owners, ∀ k ∈ w.owners,
      between A p a i k = max (between A p a i m) (between A p a m k) := by
  have full : insert m u.owners ∪ w.owners = univ := by
    rw [insert_union,b.partition,insert_eq_of_mem (mem_univ _)]
  have q := h.outward b.left m
  rw [h.out_debit b.left at_m,←Limb.toll] at q
  have r := h.internal b.right
  have lwr := cutPrice_subadd (A:=A) (p:=p) (a:=a) (mem_insert_self m u.owners) outside
  rw [full,h.cutPrice_all level] at lwr
  have total := (b.bills (l:=l)).trans h.one
  have exacts : cutPrice A p a (insert m u.owners) + cutPrice A p a w.owners = 1 :=
    (add_le_add q r).trans_eq total |>.antisymm lwr
  refine ⟨by linarith only [exacts,total,r,q],by linarith only [exacts,total,r,q],?_⟩
  intro i hi k hk
  exact cutPrice_cross (mem_insert_self m u.owners) outside
    (by rw [full,h.cutPrice_all level,exacts]) (mem_insert_of_mem hi) hk

/-- A mark encountered while traversing an arm from an unmarked site
belongs to the descendants of that arm. This holds before quotienting. -/
theorem Frozen.cut_owner (b : Glued T τ u w) (at_m : touches A p g m u.root)
    (away : ¬ touches A p g m w.root) : m ∈ u.owners := by
  by_contra outside
  have in_w : m ∈ w.owners := (mem_union.mp
    (show m ∈ u.owners ∪ w.owners from b.partition.symm ▸ mem_univ m)).resolve_left outside
  have upper := h.outward b.left m
  unfold touches at at_m
  rw [at_m,zero_add] at upper
  have total := (b.bills (l:=l)).trans h.one
  unfold Limb.toll at total
  have lower := cutPrice_subadd (A:=A) (p:=p) (a:=a) (mem_insert_self m u.owners) in_w
  rw [insert_union,b.partition,insert_eq_of_mem (mem_univ _),h.cutPrice_all level] at lower
  have small : l u.key ≤ 0 := by linarith only [total,upper,lower,h.internal b.right]
  apply away
  rw [touches,h.out_debit b.right at_m,← b.same]
  exact small.antisymm (h.nonneg _)

omit level in
theorem Frozen.cut_head (b : Track T τ x u) (start : touches A p g m x)
    (out : ¬ touches A p g m u.root) : 0 < l u.key := by
  refine (h.nonneg _).lt_of_ne ?_
  intro zero
  exact out ((h.out_debit b start).trans zero.symm)

omit level in
theorem Frozen.cannot_share (b : Track T τ x u) (pos : 0 < l u.key)
    (hit : touches A p g m u.root) : ¬ touches A p g m x := by
  intro at_m
  exact pos.ne' ((h.out_debit b at_m).symm.trans hit)

omit h level in
theorem separated.pivot (distinct : separated A p g) (T : Topology M J)
    (τ : Colour ≃ Colour) (hit : touches A p g m (joint j)) :
    ∃ e j u v w, Pivot T τ (touches A p g m) m e j u v w := by
  have only (i) (k : touches A p g m (leaf i)) : i = m :=
    Classical.byContradiction fun ne => (distinct i m ne).ne' k
  exact outermost T τ only hit

end Oct.Bridge.Rooted
