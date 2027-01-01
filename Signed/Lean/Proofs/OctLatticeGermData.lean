import MotionSpokePath
import MotionTiltMetric
import MarkedFlipRun
import MarkedBendEarn
import MarkedReindex

/-!
Visibility at one marked contact. No cap and no positivity are assumed on the input polygon.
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

/-- The positive-disk input and weak-disk output share the same statement. -/
def Short (T : Mesh V) (p : V → XY) : Prop :=
  ∀ (z x : V) (B : T.Pt) (H : Motion.Spoke.Form), 0 < N (p x-p z) →
    base T p x z = N (p x-p z) → MST.bottle (base T p) x z = N (p x-p z) →
    Motion.Spoke.Sight T p (T.atLabel z) B → 0 < H (Motion.Spoke.vec p z B) →
    Motion.Spoke.Above T p z H B (T.atLabel x) →
    Motion.Spoke.Sight T p (T.atLabel z) (T.atLabel x) ∧
      ∃ U, Motion.Spoke.Sight T p (T.atLabel z) U ∧ Motion.Spoke.Sight T p U B ∧
        Motion.Spoke.Sight T p U (T.atLabel x) ∧
        ∃ f ∈ Set.Ioc (0:ℝ) 1, T.coords p U = mix f (p z) (T.coords p B)

abbrev coord (p : V → XY) (x : Point D) := (develop D (dev p) x).pt
abbrev solid (D : Complex V) (p : V → XY) := Solid D (dev p)
abbrev δ (p : V → XY) (x y : Point D) := pathDist D (dev p) x y
abbrev cost (p : V → XY) (x y : Label D) := labelDist D (dev p) x y
abbrev bott (p : V → XY) (x y : Label D) := MST.bottle (cost p) x y
abbrev pt (x : Label D) := asPoint D x

@[simp] theorem at_mark (p : V → XY) (x : Label D) : coord p (pt x) = p x.val := by
  rw [coord,pt,develop_vertex]
  rfl

def Chord (p : V → XY) (x y : Point D) :=
  gauge D p x y = G 0 (coord p x - coord p y)

def High (p : V → XY) (z : Label D) (H : Motion.Spoke.Form) (x y : Point D) :=
  Relation.ReflTransGen (fun u v => Chord p u v ∧
    0 < H (coord p u-p z.val) ∧ 0 ≤ H (coord p v-p z.val)) x y

structure Tight (p : V → XY) (z x : Label D) : Prop where
  pos : 0 < N (p x.val - p z.val)
  arc : cost p x z = N (p x.val - p z.val)
  exact : bott p x z = N (p x.val - p z.val)

def Early (p : V → XY) (z : Label D) (B U : Point D) :=
  Chord p (pt z) U ∧ Chord p U B ∧
    ∃ f ∈ Set.Ioc (0:ℝ) 1, coord p U = mix f (p z.val) (coord p B)

def Front (D : Complex V) (p : V → XY) : Prop :=
  ∀ (z x : Label D) (B : Point D) (H : Motion.Spoke.Form), Tight p z x →
    Chord p (pt z) B → 0 < H (coord p B - p z.val) → High p z H B (pt x) →
    Chord p (pt z) (pt x) ∧ ∃ U, Early p z B U ∧ Chord p U (pt x)

theorem lower (g : solid D p) (x y : Point D) :
    G 0 (coord p x - coord p y) ≤ gauge D p x y :=
  ((g _ _).changeDev (roundDev _ p)).chord

theorem Chord.symm {x y : Point D} (s : Chord p x y) (g : solid D p) : Chord p y x := by
  rw [Chord,g.test.sym,Rounded.G_sub_comm]
  exact s

end Germ

end
end Oct.Lattice
