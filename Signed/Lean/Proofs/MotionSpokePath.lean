import MotionSpokeVisible

/-! A chain of straight chords in a closed supporting half-plane.
The starting point of each chord is strictly in the half-plane. -/

set_option autoImplicit false
noncomputable section
open Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V]

abbrev Sight (T : Mesh V) (p : V → XY) (u v : T.Pt) :=
  T.rho 0 p u v = G 0 (T.coords p u - T.coords p v)

def Above (T : Mesh V) (p : V → XY) (z : V) (H : Form) (u v : T.Pt) :=
  Relation.ReflTransGen (fun x y => Sight T p x y ∧
    0 < H (vec p z x) ∧ 0 ≤ H (vec p z y)) u v

end Oct.Motion.Spoke
