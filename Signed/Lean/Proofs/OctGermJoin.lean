import OctGermContact
import BridgeGuardPatch

/-! A common chord joins the two positive sides in the original
weak disk. One test segment inside each arm suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Oct.Lattice.Assembly.Sector
open Marked Motion Motion.Spoke
open Bridge.Rooted
open Extremal (dev)
open FixedType.Barrier
open Smooth (G)
open scoped Classical

variable {Z : Type} [DecidableEq Z] {A : Motion.Mesh Z}
  {p : Z → XY} {H : Spoke.Form} {z : Z} {o b r : A.Pt}

theorem intermediate (line : Spoke.Sight A p o b)
    (cost : A.rho 0 p o r + A.rho 0 p r b = A.rho 0 p o b)
    (origin : A.coords p o = p z)
    (ne : A.coords p r - A.coords p o ≠ 0)
    (h : 0 < H (vec p z b)) :
    Spoke.Sight A p r b ∧ 0 < H (vec p z r) := by
  let x := A.coords p o - A.coords p r
  let y := A.coords p r - A.coords p b
  have k : x+y = A.coords p o - A.coords p b := sub_add_sub_cancel _ _ _
  have low : G 0 x ≤ A.rho 0 p o r := (A.reaches 0 p o r).chord
  have high : G 0 y ≤ A.rho 0 p r b := (A.reaches 0 p r b).chord
  have top : A.rho 0 p o r + A.rho 0 p r b = G 0 (x+y) :=
    cost.trans (line.trans (congrArg (G 0) k.symm))
  have eq := le_antisymm (Smooth.G_add_le 0 x y) ((add_le_add low high).trans_eq top)
  refine ⟨le_antisymm (le_of_add_le_add_left
      ((add_le_add low le_rfl).trans (top.trans eq).le)) high, ?_⟩
  obtain ⟨s, hs, d⟩ := Germ.piece_factor x y eq
  rw [k] at d
  change A.coords p o - A.coords p r = _ at d
  have nd : A.coords p r - A.coords p o = s • (A.coords p b - A.coords p o) := by
    rw [← neg_sub, d, ← smul_neg, neg_sub]
  have pos : 0 < s := lt_of_le_of_ne hs.1 (fun e => ne (by rw [nd, ← e, zero_smul]))
  unfold vec at h ⊢
  rw [← origin, nd, map_smul, smul_eq_mul, origin]
  exact mul_pos pos h

end Oct.Lattice.Assembly.Sector
