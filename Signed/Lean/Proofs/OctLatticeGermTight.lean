import OctLatticeGermFork

/-!
A tight contact cannot straddle a zero seam. Bottlenecks use all labels of each side.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

namespace Germ

open Finset Marked
open Motion (XY Mesh mix)
open Motion.Tilt (base)
open Extremal (dev)
open Smooth (G)
open scoped Classical

variable {V W : Type} [DecidableEq V] [DecidableEq W] {D C L R : Complex V}
    {E : Complex W} {p : V → XY} {q : W → XY}

namespace Forked
variable (F : Forked D L R p) {u v : Point D} {z x : Label D}

theorem mark_zero (h : F.Kept (pt x)) : cost p x (F.left.lift (F.left.lab x)) = 0 := by
  have y := F.zero h
  rw [F.left.mark] at y
  exact y

theorem track (hx : F.Kept (pt x)) (hz : F.Kept (pt z)) :
    bott p x z ≤ bott p (F.left.lab x) (F.left.lab z) := by
  have pos := MST.bottle_nonneg (cost p) (F.left.lab x) (F.left.lab z)
  have zero (i j : Label D) (h : cost p i j = 0) : bott p i j ≤ 0 :=
    (MST.bottle_edge (show 0 ≤ cost p i j from F.ok.travel.nn _ _)).trans_eq h
  refine (MST.bottle_tri _ _ (F.left.lift (F.left.lab x)) _).trans
    (max_le ((zero _ _ (F.mark_zero hx)).trans pos) ?_)
  refine (MST.bottle_tri _ _ (F.left.lift (F.left.lab z)) _).trans
    (max_le (MST.bott_map F.left.lift F.left.cost_le _ _) ?_)
  exact (zero _ _ ((F.ok.travel.sym _ _).trans (F.mark_zero hz))).trans pos

theorem tight (h : Tight p z x) (hz : F.Kept (pt z)) (hx : F.Kept (pt x)) :
    Tight p (F.left.lab z) (F.left.lab x) := by
  have u := (le_add_of_nonneg_right (F.right.ok.travel.nn _ _)).trans (F.sides (pt x) (pt z))
  rw [F.left.mark,F.left.mark] at u
  have lo := h.exact.ge.trans (F.track hx hz)
  have ge := MST.bottle_edge (show 0 ≤ cost p (F.left.lab x) (F.left.lab z) from
    F.left.ok.travel.nn _ _)
  have up : cost p (F.left.lab x) (F.left.lab z) ≤ N (p x.val - p z.val) := u.trans_eq h.arc
  constructor <;> rw [F.kept_label hx,F.kept_label hz]
  · exact h.pos
  · exact le_antisymm up (lo.trans ge)
  · exact le_antisymm (ge.trans up) lo

theorem far (h : ¬ F.Kept (pt x)) :
    cost p x (F.left.lift F.left.pole) ≤ F.right.rad (pt x) := by
  have r := (F.reach (pt x)).1
  rw [F.forget h] at r
  exact r

theorem root : F.left.lift F.left.pole = F.right.lift F.right.pole := Subtype.ext F.pole

theorem no_split (h : Tight p z x) (hx : ¬F.Kept (pt x))
    (hz : ¬F.rev.Kept (pt z)) : False := by
  have lx : 0 < F.right.rad (pt x) := lt_of_le_of_ne (F.right.nn _) (Ne.symm hx)
  have lz : 0 < F.left.rad (pt z) := lt_of_le_of_ne (F.left.nn _) (Ne.symm hz)
  have bound := F.sides (pt x) (pt z)
  rw [F.forget hx,show F.right.pr (pt z) = pt F.right.pole from F.rev.forget hz,
    show δ p (pt F.left.pole) (F.left.pr (pt z)) = F.left.rad (pt z) from
      F.left.ok.travel.sym _ _] at bound
  change F.left.rad (pt z) + F.right.rad (pt x) ≤ cost p x z at bound
  have le (i j : Label D) := MST.bottle_edge (show 0 ≤ cost p i j from F.ok.travel.nn _ _)
  have s := (MST.bottle_tri (cost p) x (F.left.lift F.left.pole) z).trans
    (max_le_max ((le _ _).trans (F.far hx)) ((le _ _).trans (by
      rw [F.root,cost,labelDist,F.ok.travel.sym]
      exact F.rev.far hz : cost p (F.left.lift F.left.pole) z ≤ F.left.rad (pt z))))
  have k : cost p x z ≤ max (F.right.rad (pt x)) (F.left.rad (pt z)) :=
    h.arc.le.trans (h.exact.ge.trans s)
  exact (max_lt (lt_add_of_pos_left _ lz) (lt_add_of_pos_right _ lx)).not_ge (bound.trans k)

theorem select (h : Tight p z x) :
    (F.Kept (pt z) ∧ F.Kept (pt x)) ∨ (F.rev.Kept (pt z) ∧ F.rev.Kept (pt x)) := by
  by_cases a : F.Kept (pt z)
  · by_cases b : F.Kept (pt x)
    · exact .inl ⟨a,b⟩
    exact .inr ⟨Classical.byContradiction (F.no_split h b),(F.disj _).resolve_left b⟩
  exact .inr ⟨(F.disj _).resolve_left a,Classical.byContradiction (fun b => F.rev.no_split h b a)⟩

end Forked

end Germ

end
end Oct.Lattice
