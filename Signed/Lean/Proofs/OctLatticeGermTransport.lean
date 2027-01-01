import OctLatticeGermTransit

/-!
Visibility, contact tightness and local conclusions survive exact metric transfers.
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

namespace Transit
variable (F : Transit D p E q) {z x : Label D} {u v : Point D}

theorem at_label (x : Label D) : q (F.lab x).val = p x.val := by
  rw [←at_mark q (F.lab x),←F.mark,F.place,at_mark]

theorem chord : Chord q (F.send u) (F.send v) ↔ Chord p u v := by
  rw [Chord,Chord,F.metric,F.place,F.place]

theorem track (x z : Label D) : bott p x z ≤ bott q (F.lab x) (F.lab z) := by
  choose f h using F.names
  have le (i j) : cost p (f i) (f j) ≤ cost q i j := by
    rw [← F.edge,h,h]
  have step (a : Label D) : bott p a (f (F.lab a)) ≤ 0 := by
    refine (MST.bottle_edge (show 0 ≤ cost p a (f (F.lab a)) from F.src.travel.nn _ _)).trans ?_
    rw [←F.edge,h]
    exact (F.dst.travel.refl _).le
  have step' (a : Label D) : bott p (f (F.lab a)) a ≤ 0 := by
    rw [bott,MST.bottle_symm (d:=cost p) (fun i j => F.src.travel.sym (pt i) (pt j))]
    exact step a
  have pos := MST.bottle_nonneg (cost q) (F.lab x) (F.lab z)
  refine (MST.bottle_tri _ _ (f (F.lab x)) _).trans (max_le ((step _).trans pos) ?_)
  exact (MST.bottle_tri _ _ (f (F.lab z)) _).trans
    (max_le (MST.bott_map f le _ _) ((step' _).trans pos))

theorem tight (h : Tight p z x) : Tight q (F.lab z) (F.lab x) := by
  constructor
  · rw [F.at_label,F.at_label]; exact h.pos
  · rw [F.at_label,F.at_label,F.edge,h.arc]
  · rw [F.at_label,F.at_label]
    apply le_antisymm _ (h.exact.ge.trans (F.track x z))
    exact (MST.bottle_edge (show 0 ≤ cost q (F.lab x) (F.lab z) from F.dst.travel.nn _ _)).trans
      ((F.edge x z).trans h.arc).le

theorem high {H : Motion.Spoke.Form} (h : High p z H u v) :
    High q (F.lab z) H (F.send u) (F.send v) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    apply Relation.ReflTransGen.tail ih
    rw [F.chord,F.place,F.place,F.at_label]
    exact h

theorem pull (v : Point E) : ∃ u : Point D,
    coord p u = coord q v ∧ ∀ w, Chord q v (F.send w) → Chord p u w := by
  obtain ⟨u,eq,d⟩ := F.points v
  refine ⟨u,eq,fun w h => le_antisymm ?_ (lower F.src _ _)⟩
  rw [eq,←F.metric,← F.place w]
  refine (F.dst.test.tri (F.send u) v (F.send w)).trans ?_
  rw [F.dst.test.sym (F.send u) v,d,zero_add,h]

include F in
theorem front (k : Front E q) : Front D p := by
  intro z x B H h straight pos above
  have g := F.high above
  rw [F.mark] at g
  have l := F.chord.mpr straight
  rw [F.mark] at l
  obtain ⟨w,U,⟨u,v,f,ht,e⟩,s⟩ := k _ _ _ H (F.tight h) l
    (by rw [F.place,F.at_label];exact pos) g
  rw [←F.mark,←F.mark] at w
  obtain ⟨b,eq,y⟩ := F.pull U
  rw [←F.mark] at s u
  rw [F.place,F.at_label] at e
  exact ⟨F.chord.mp w,b,⟨(y _ (u.symm F.dst)).symm F.src,y _ v,f,ht,eq.trans e⟩,y _ s⟩

end Transit

end Germ

end
end Oct.Lattice
