import OctLatticeGermHigh
import OctLatticeGermGate

/-!
Two tight contacts joined above a supporting line survive in a single component, including zero seams.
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

/-- The pair together with an oriented, strictly separated contact chain. -/
def Barrier (D : Complex V) (p : V → XY) : Prop :=
  ∀ (z x y : Label D) (H : Motion.Spoke.Form), Tight p z x → Tight p z y →
    N (p x.val-p y.val) < max (N (p x.val-p z.val)) (N (p y.val-p z.val)) →
    Chord p (pt z) (pt x) → Chord p (pt z) (pt y) →
    0 < H (p x.val-p z.val) → 0 < H (p y.val-p z.val) →
    High p z H (pt x) (pt y) →
    bott p x y < max (N (p x.val-p z.val)) (N (p y.val-p z.val))

theorem Transit.barrier (F : Transit D p E q) (b : Barrier E q) : Barrier D p := by
  intro z x y H k m s l r a c h
  have u := F.high h
  have f := F.chord.mpr l
  have g := F.chord.mpr r
  simp only [F.mark] at u f g
  have w := b _ _ _ H (F.tight k) (F.tight m)
    (by simp only [F.at_label];exact s) f g
    (by simp only [F.at_label];exact a) (by simp only [F.at_label];exact c) u
  simp only [F.at_label] at w
  exact (F.track x y).trans_lt w

theorem High.rev {u v : Point D} {z : Label D} {H : Motion.Spoke.Form}
    (h : High p z H u v) (g : solid D p) (s : 0 < H (coord p v-p z.val)) :
    High p z H v u := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    exact Relation.ReflTransGen.head ⟨e.1.symm g,s,e.2.1.le⟩ (ih e.2.1)

namespace Forked
variable (F : Forked D L R p) {u v : Point D} {z x : Label D}

variable {y : Label D} {H : Motion.Spoke.Form}

theorem linked (hz : F.Kept (pt z)) (hx : F.Kept (pt x)) (s : 0 < H (p x.val - p z.val))
    (h : High p z H (pt y) (pt x)) :
    0 < H (coord p (F.left.pr (pt y)) - p (F.left.lab z).val) := by
  rcases F.high hz h with e|⟨v,_⟩
  · rw [zero_coord F.left.ok e,F.kept_coord hx,F.kept_label hz,at_mark]
    exact s
  exact v

theorem contact_side (hz : F.Kept (pt z)) (hx : F.Kept (pt x))
    (s : 0 < H (p x.val - p z.val)) (h : High p z H (pt y) (pt x)) (k : Tight p z y) :
    F.Kept (pt y) := by
  by_contra bad
  have l := F.linked hz hx s h
  have e := (F.select k).resolve_left (fun w => bad w.2)
  have d : gauge L p (F.left.pr (pt z)) (pt F.left.pole) = 0 :=
    F.left.ok.test_zero e.1
  rw [F.forget bad,←zero_coord F.left.ok d,F.left.mark z,at_mark,sub_self,map_zero] at l
  exact lt_irrefl _ l

theorem project_barrier (b : Barrier L p) (hz : F.Kept (pt z)) (hx : F.Kept (pt x))
    (k : Tight p z x) (m : Tight p z y)
    (s : N (p x.val-p y.val) < max (N (p x.val-p z.val)) (N (p y.val-p z.val)))
    (l : Chord p (pt z) (pt x)) (r : Chord p (pt z) (pt y))
    (a : 0 < H (p x.val-p z.val)) (c : 0 < H (p y.val-p z.val))
    (h : High p z H (pt x) (pt y)) :
    bott p x y < max (N (p x.val-p z.val)) (N (p y.val-p z.val)) := by
  have hy := F.contact_side hz hx a (h.rev F.ok (by rw [at_mark]; exact c)) m
  have u : High p (F.left.lab z) H (F.left.pr (pt x)) (F.left.pr (pt y)) := by
    rcases F.high hz h with e|⟨_,w⟩
    · exact High.final F.left.ok Relation.ReflTransGen.refl e
        (by rw [F.kept_label hz,F.kept_coord hx,at_mark];exact a)
    exact w
  have f := (F.chord l).1
  have g := (F.chord r).1
  simp only [F.left.mark] at u f g
  have ex := F.kept_label hx
  have ey := F.kept_label hy
  have ez := F.kept_label hz
  have w := b _ _ _ H (F.tight k hz hx) (F.tight m hz hy)
    (by rw [ex,ey,ez];exact s) f g (by rw [ex,ez];exact a) (by rw [ey,ez];exact c) u
  rw [ex,ey,ez] at w
  exact (F.track hx hy).trans_lt w

theorem barrier (l : Barrier L p) (r : Barrier R p) (F : Forked D L R p) : Barrier D p := by
  intro z x y H k m s f g a c h
  rcases F.select k with ⟨i,j⟩|⟨i,j⟩
  · exact F.project_barrier l i j k m s f g a c h
  exact F.rev.project_barrier r i j k m s f g a c h

end Forked

end Germ

end
end Oct.Lattice
