import BridgeCutCluster
/-! Bound the number of marks used by two disjoint components without identifying the discarded branches. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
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
variable [Fintype M] [Fintype J] {P Q : Part A M}

omit [Fintype M] [Fintype J] in
theorem Front.count (f : Front T A a p t l g x u P) :
    Fintype.card P.I ≤ u.marks.length := by
  have names : P.names.card = Fintype.card P.I := by
    rw [Part.names,card_image_of_injective _ f.distinct,card_univ]
  rw [←names]
  apply (card_le_card f.belongs).trans
  exact List.toFinset_card_le u.marks

variable (s : SplitAt T τ A a p t l g m e j u v w P Q)
include s

theorem SplitAt.count : Fintype.card P.I + Fintype.card Q.I ≤ Fintype.card M := by
  have q := s.glued.card
  rw [Limb.marks,List.length_append] at q
  apply le_trans (add_le_add s.first.toFront.count s.second.toFront.count)
  exact Nat.le_of_add_le_add_right
    ((Nat.add_le_add_left (show 1 ≤ w.marks.length from w.positive) _).trans_eq q)

theorem SplitAt.large : 10 ≤ Fintype.card M :=
  le_trans (add_le_add s.first.many s.second.many) s.count

theorem SplitAt.contacts (i : P.I) (k : Q.I) :
    between A p a (P.name i) (Q.name k) =
    max (between A p a (P.name i) m) (between A p a m (Q.name k)) :=
  s.across _ (s.first.belongs (P.has i)) _ (s.second.belongs (Q.has k))

theorem SplitAt.exits :
    P.tree.sgn P.start = Q.tree.sgn Q.start ∧
    P.tree.colour P.start ≠ Q.tree.colour Q.start := by
  rw [s.first.sign,s.second.sign,s.first.colour,s.second.colour]
  cases s.glued.left with
  | fork _ cycle left right =>
    rw [left.link.rev.exit,right.link.rev.exit]
    exact ⟨rfl,cycle.distincts.2.2⟩


end Oct.Bridge.Rooted
