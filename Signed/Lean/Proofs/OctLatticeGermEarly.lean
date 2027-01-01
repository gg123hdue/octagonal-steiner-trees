import OctLatticeGermRetract

/-!
A projected initial segment has positive length, and the short visibility certificate lifts intact.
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

theorem lift_early (h : F.Kept (pt z)) (k : Chord p v (pt z))
    {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (e : coord p (F.left.pr v)-p z.val = t • (coord p v - p z.val))
    {w : Point L} (a : Early p (F.left.lab z) (F.left.pr v) w) :
    Early p z v (F.left.up w) := by
  obtain ⟨s,j,r,hr,c⟩ := a
  have l := F.early_test h k ⟨ht.1.le,ht.2⟩ (by rw [at_mark];exact e)
  rw [at_mark] at l
  rw [F.kept_label h] at c
  rw [←F.left.mark] at s
  have m : coord p w = mix (r*t) (p z.val) (coord p v) := by
    rw [c,show coord p (F.left.pr v) = t • (coord p v-p z.val) + p z.val from
      (sub_eq_iff_eq_add.mp e)]
    unfold mix
    module
  have tr := (mul_le_of_le_one_left ht.1.le hr.2).trans ht.2
  refine ⟨(F.lift_chord h (s.symm F.left.ok)).symm F.ok,?_,r*t,
    ⟨mul_pos hr.1 ht.1,tr⟩,by rw [F.left.coords,m]⟩
  have g := j.symm F.left.ok
  have diff : coord p (F.left.pr v) - coord p w = (1-r) • (coord p (F.left.pr v)-p z.val) := by
    rw [c]
    unfold mix
    module
  rw [Chord,diff,e,Smooth.G_smul,abs_of_nonneg (sub_nonneg.mpr hr.2),
    Smooth.G_smul,abs_of_pos ht.1] at g
  suffices Chord p v (F.left.up w) from this.symm F.ok
  refine le_antisymm ((F.ok.test.tri _ (F.left.up (F.left.pr v)) _).trans
    ((add_le_add l ((F.left.test _ _).trans_eq g)).trans ?_)) (lower F.ok _ _)
  rw [F.left.coords,m,show coord p v - mix (r*t) (p z.val) (coord p v) =
    (1-r*t) • (coord p v - p z.val) by unfold mix; module,
    Smooth.G_smul,abs_of_nonneg (sub_nonneg.mpr tr)]
  exact le_of_eq (by ring)


theorem project_front (s : Front L p) {H : Motion.Spoke.Form}
    (h : Tight p z x) (k : Chord p (pt z) v)
    (pos : 0 < H (coord p v - p z.val)) (path : High p z H v (pt x))
    (hz : F.Kept (pt z)) (hx : F.Kept (pt x)) :
    Chord p (pt z) (pt x) ∧ ∃ U, Early p z v U ∧ Chord p U (pt x) := by
  obtain ⟨a,t,ht,e⟩ := F.chord (k.symm F.ok)
  rw [F.kept_coord hz,at_mark] at e
  rw [F.left.mark] at a
  have b := F.high hz path
  have gt : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro r
    rw [←r,zero_smul] at e
    rcases b with d|⟨u,_⟩
    · rw [zero_coord F.left.ok d,F.kept_coord hx,at_mark] at e
      exact h.pos.ne (by rw [e,N_zero])
    rw [F.kept_label hz,e,map_zero] at u
    exact (lt_irrefl _ u)
  have c : 0 < H (coord p (F.left.pr v)-p (F.left.lab z).val) := by
    rw [F.kept_label hz,e,map_smul,smul_eq_mul]
    exact mul_pos gt pos
  have q : High p (F.left.lab z) H (F.left.pr v) (F.left.pr (pt x)) := by
    rcases b with d|⟨_,u⟩
    · exact High.final F.left.ok (Relation.ReflTransGen.refl) d c
    exact u
  rw [F.left.mark] at q
  obtain ⟨m,w,l,j⟩ := s _ _ _ H (F.tight h hz hx) (a.symm F.left.ok) c q
  rw [←F.left.mark x] at j m
  have straight := (F.lift_chord (w:=F.left.pr (pt x)) hz
    (by rw [F.left.mark z];exact m.symm F.left.ok)).symm F.ok
  exact ⟨straight.shift F.ok ((F.ok.test.sym _ _).trans (F.nul hx)),F.left.up w,
    F.lift_early hz (k.symm F.ok) ⟨gt,ht.2⟩ e l,F.lift_chord hx j⟩

theorem front (l : Front L p) (r : Front R p) (F : Forked D L R p) : Front D p := by
  intro z x B H h k pos path
  rcases F.select h with ⟨a,b⟩|⟨a,b⟩
  · exact F.project_front l h k pos path a b
  exact F.rev.project_front r h k pos path a b

end Forked

end Germ

end
end Oct.Lattice
