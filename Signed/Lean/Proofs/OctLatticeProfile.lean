import OctLatticeLevel
import OctLatticeStraight

/-!
Lifting a planar equality to a genuine positive marked disk, preserving the original indexing.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Extremal (Split)
variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {s : Finset Plane} {m : ↥s → Label D} {L : List (Point D × Point D)}
    {c : ℝ}

/-- The lift keeps the original labels and all their pairwise merge thresholds. -/
structure Profile (s : Finset Plane) (D : Complex V) (p : V → Plane)
    (m : ↥s → Label D) : Prop where
  polygon : Polygon D
  positive : Positive D p
  marks : Function.Injective m
  places : ∀ i, p (m i).val = i.val
  cost : markedS D p (univ.image m) = steiner dist s
  bill : MST.price (labelDist D p) (univ.image m) = terminalPrice s
  levels : ∀ i j, MST.bottle (labelDist D p) (m i) (m j) = level s i.val j.val

theorem profile (g : Comparison (Subtype.val : ↥s → Plane) c D p m L) (exactly : Exact s)
    (low : c ≤ steiner dist s) : Profile s D p m := by
  unfold Exact at exactly
  have a : terminalPrice s ≤ MST.price (labelDist D p) (univ.image m) := g.price univ
  have b : markedS D p (univ.image m) ≤ c := g.steiner_le univ
  have q : alpha * MST.price (labelDist D p) (univ.image m) ≤ markedS D p (univ.image m) :=
    Oct.marked_disk g.polygon (g.positive.valid g.polygon) _
  have t : MST.price (labelDist D p) (univ.image m) = terminalPrice s :=
    le_antisymm (le_of_mul_le_mul_left
      (q.trans ((b.trans low).trans_eq exactly)) alpha_pos) a
  have w : markedS D p (univ.image m) = steiner dist s := by
    rw [t,← exactly] at q
    exact le_antisymm (b.trans low) q
  have cmp := MST.bottle_ultra (g.polygon.label_symm p)
  have h := MST.bottle_ultra (d:=planeDist (Subtype.val : ↥s → Plane)) (fun _ _ => dist_comm _ _)
  have ready := Transfer.measure cmp g.marks univ
  have all := Transfer.rigid h (Transfer.pull cmp m) (s:=univ)
    (fun i _ j _ => g.bottle i j) (ready.symm.trans t).le
  refine ⟨g.polygon,g.positive,g.marks,g.places,w,t,?_⟩
  intro i j
  rw [level_of s i j]
  exact (all i (mem_univ _) j (mem_univ _)).symm

theorem Uncut.lift (h : Uncut s) (e : Exact s) (many : 3 ≤ s.card) :
    ∃ (D : Complex (Copy (Nodes ↥s))) (p : Copy (Nodes ↥s) → Plane)
      (m : ↥s → Label D), Profile s D p m := by
  obtain ⟨P,K,t,price⟩ := h.straight many
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨D,p,m,L,g⟩ := t.lift ⟨x,hx⟩
  exact ⟨D,p,m,profile g e price⟩

theorem Profile.equality (h : Profile s D p m) (e : Exact s) :
    markedS D p (univ.image m) = alpha * MST.price (labelDist D p) (univ.image m) := by
  rw [h.cost,h.bill]
  exact e

end Assembly

end
end Oct.Lattice
