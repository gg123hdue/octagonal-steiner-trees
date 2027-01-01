import OctLatticeGermChord

/-!
An upper-half-plane chain projects to a chain, after coalescing steps of zero test length.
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

variable {u v w : Point D} {z : Label D} {H : Motion.Spoke.Form}

theorem zero_coord (g : solid D p) (h : gauge D p u v = 0) : coord p u = coord p v := by
  by_contra n
  exact (Smooth.G_pos 0 (sub_ne_zero.mpr n)).not_ge ((lower g u v).trans_eq h)

theorem Chord.shift (h : Chord p u v) (g : solid D p) (d : gauge D p v w = 0) :
    Chord p u w := by
  refine le_antisymm ((g.test.tri u v w).trans ?_) (lower g _ _)
  rw [d,add_zero,← zero_coord g d]
  exact h.le

theorem High.final (g : solid D p) (h : High p z H u v) (d : gauge D p v w = 0)
    (hu : 0 < H (coord p u - p z.val)) : High p z H u w := by
  cases h with
  | refl =>
    apply Relation.ReflTransGen.single
    rw [←zero_coord g d]
    exact ⟨by rw [Chord,d,←zero_coord g d,sub_self,Smooth.G_zero],hu,hu.le⟩
  | tail h h' =>
    apply Relation.ReflTransGen.tail h
    exact ⟨h'.1.shift g d,h'.2.1,by rw [←zero_coord g d];exact h'.2.2⟩

namespace Forked
variable (F : Forked D L R p)

theorem high_step (hz : F.Kept (pt z)) (h : Chord p u v)
    (a : 0 < H (coord p u-p z.val)) (b : 0 ≤ H (coord p v-p z.val)) :
    gauge L p (F.left.pr u) (F.left.pr v) = 0 ∨
    (0 < H (coord p (F.left.pr u)-p (F.left.lab z).val) ∧
      0 ≤ H (coord p (F.left.pr v)-p (F.left.lab z).val)) := by
  obtain ⟨c,t,ht,e⟩ := F.chord h
  rcases ht.1.eq_or_lt with r|r
  · left
    rw [←r,zero_smul] at e
    exact c.trans (by rw [e,Smooth.G_zero])
  rw [F.kept_label hz]
  have m := sub_nonneg.mpr ht.2
  have l : H (coord p (F.left.pr u)-p z.val) - H (coord p (F.left.pr v)-p z.val) =
      t*(H (coord p u-p z.val)-H (coord p v-p z.val)) := by
    rw [←map_sub,←map_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,e,
      map_smul,smul_eq_mul]
  by_cases hu : F.Kept u
  · rw [F.kept_coord hu] at l ⊢
    exact .inr ⟨a,by linarith [mul_nonneg m a.le,mul_nonneg r.le b]⟩
  by_cases hv : F.Kept v
  · rw [F.kept_coord hv] at l ⊢
    exact .inr ⟨by linarith [mul_pos r a,mul_nonneg m b],b⟩
  left
  rw [F.forget hu,F.forget hv,F.left.ok.test.refl]

theorem high (hz : F.Kept (pt z)) (h : High p z H u v) :
    gauge L p (F.left.pr u) (F.left.pr v) = 0 ∨
    (0 < H (coord p (F.left.pr u)-p (F.left.lab z).val) ∧
      High p (F.left.lab z) H (F.left.pr u) (F.left.pr v)) := by
  have g := F.left.ok
  induction h with
  | refl => exact .inl (g.test.refl _)
  | @tail v w _ s ih =>
    rcases F.high_step hz s.1 s.2.1 s.2.2 with d|k
    · rcases ih with e|⟨a,b⟩
      · exact .inl (le_antisymm ((g.test.tri _ (F.left.pr v) _).trans (by rw [e,d,add_zero]))
          (g.test.nn _ _))
      exact .inr ⟨a,b.final g d a⟩
    have c := (F.chord s.1).1
    rcases ih with e|⟨a,b⟩
    · have pos := (zero_coord g e).symm
      have a : 0 < H (coord p (F.left.pr u)-p (F.left.lab z).val) := by rw [←pos];exact k.1
      have l := ((c.symm g).shift g ((g.test.sym _ _).trans e)).symm g
      exact .inr ⟨a,Relation.ReflTransGen.single ⟨l,a,k.2⟩⟩
    exact .inr ⟨a,Relation.ReflTransGen.tail b ⟨c,k⟩⟩

end Forked

end Germ

end
end Oct.Lattice
