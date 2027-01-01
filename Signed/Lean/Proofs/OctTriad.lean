import OctNonsmooth
/-! A canonical balanced system in the polar octagon. Every unit
triple sharing an exposed polar vertex has the same other two forces. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Lattice
local notation "V" => (ℝ × ℝ)
variable {x y z f g h : V} {T : V → V}

structure Tri (x y z f g h : V) : Prop where
  fst : Unit x f
  snd : Unit y g
  trd : Unit z h
  sum : f + g + h = 0

namespace Tri
theorem rotate (r : Tri x y z f g h) : Tri y z x g h f :=
  ⟨r.snd,r.trd,r.fst,by rw [add_comm (g+h) f,←add_assoc,r.sum]⟩

theorem flip (r : Tri x y z f g h) : Tri x z y f h g :=
  ⟨r.fst,r.trd,r.snd,by rw [add_right_comm]; exact r.sum⟩

theorem moves (r : Tri x y z f g h) (ht : Move T) :
    Tri (T x) (T y) (T z) (T f) (T g) (T h) := by
  have he : f = -h-g := by
    rw [eq_sub_iff_add_eq]
    exact eq_neg_of_add_eq_zero_left r.sum
  have zero : T 0 = 0 := by simpa using ht.sub (0,0) (0,0)
  have neg : T (-h) = -T h := by simpa [zero] using ht.sub 0 h
  refine ⟨r.fst.moves ht,r.snd.moves ht,r.trd.moves ht, ?_⟩
  rw [he,ht.sub,neg]
  abel

theorem narrow (r : Tri x y z f g h) : -1 < dot f y ∧ dot f y < 0 := by
  have ht := strict r.fst r.snd r.trd r.sum
  have h' := strict r.rotate.rotate.flip.fst r.rotate.rotate.flip.snd
    r.rotate.rotate.flip.trd r.rotate.rotate.flip.sum
  have hu : dot f y + dot g y + dot h y = 0 := by
    rw [←eval_add,←eval_add,r.sum]; simp [dot]
  exact ⟨by linarith [r.snd.value], ht⟩

theorem fork (r : Tri x y z f g h) : Fork f g h y z :=
  ⟨r.sum,r.snd.value,r.trd.value,r.narrow,r.flip.narrow⟩

theorem det_ne (r : Tri x y z f g h) : det f g ≠ 0 :=
  independent r.fst.value r.snd.value r.rotate.flip.narrow r.narrow.2 r.narrow.1.le

theorem force_rigid {x' y' z' g' h' : V} (r : Tri x y z f g h)
    (s : Tri x' y' z' f g' h') :
    (g=g' ∧ h=h') ∨ (g=h' ∧ h=g') := by
  apply r.fork.unique s.fork r.det_ne
  · rintro a (rfl|eq)
    · exact ⟨(r.snd.bounds s.snd.unit).2,(r.snd.bounds s.trd.unit).2⟩
    · rw [show a=h from eq]
      exact ⟨(r.trd.bounds s.snd.unit).2,(r.trd.bounds s.trd.unit).2⟩
  · rintro a (rfl|eq)
    · exact ⟨(s.snd.bounds r.snd.unit).2,(s.snd.bounds r.trd.unit).2⟩
    · rw [show a=h' from eq]
      exact ⟨(s.trd.bounds r.snd.unit).2,(s.trd.bounds r.trd.unit).2⟩

end Tri

theorem canonical : Tri (0,-1) (1,0) (-u,u) (-q,-1) (1,q^2) (r-2,2*q) := by
  have h := force_balanced (t:=q^2) ⟨le_rfl,by nlinarith [q_pos,q_lt]⟩
  have hu (i : Fin 3) : Unit (pureRay i) (force (q^2) i) :=
    ⟨pure_unit _,(h.1 i).2,(h.1 i).1.trans (pure_unit _)⟩
  have t₁ : force (q^2) 1 = (r-2,2*q) := by
    apply Prod.ext <;> simp only [force] <;> linarith [q_sq,one_add_q]
  have t₂ : force (q^2) 2 = (-q,-1) := by
    apply Prod.ext
    · simp only [force]; linarith [q_sq,one_add_q]
    · rfl
  have k := (Tri.mk (hu 0) (hu 1) (hu 2) h.2).rotate.rotate
  rw [t₁,t₂] at k
  exact k
end Oct.Select
