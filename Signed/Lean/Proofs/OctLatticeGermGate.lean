import OctLatticeGermData

/-!
A sector specified by a strictly separated chain in the abstract disk.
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

/-- The separating sector is certified intrinsically by a chain of short
chords in one open half-plane through the apex. -/
def Blocked (T : Mesh V) (p : V → XY) : Prop :=
  ∀ (z x y : V) (H : Motion.Spoke.Form),
    0 < N (p x-p z) → 0 < N (p y-p z) →
    MST.bottle (base T p) x z = N (p x-p z) →
    MST.bottle (base T p) y z = N (p y-p z) →
    N (p x-p y) < max (N (p x-p z)) (N (p y-p z)) →
    Motion.Spoke.Sight T p (T.atLabel z) (T.atLabel x) →
    Motion.Spoke.Sight T p (T.atLabel z) (T.atLabel y) →
    0 < H (p x-p z) → 0 < H (p y-p z) →
    Motion.Spoke.Above T p z H (T.atLabel x) (T.atLabel y) →
    MST.bottle (base T p) x y < max (N (p x-p z)) (N (p y-p z))

end Germ

end
end Oct.Lattice
