import OctLatticeSectorTwo
import OctLatticeFixedCore
import OctGaugeLevel
import BridgeCutScale

/-!
The model scale and the actual vectors of a split component.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly
namespace Sector

open Bridge.Rooted
open Motion (Colour ray XY)
open FixedType (factor factor_pos)

variable {M J Z : Type} [DecidableEq Z] {T : Topology M J} {τ : Colour ≃ Colour}
    {e : M ⊕ J} {j : J} {x : Node M J} {m : Option M}
    {a₁ a₂ a₃ : Limb M J} {A : Motion.Mesh Z} {a : Option M ↪ Z}
    {p : Z → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
    {P Q : Part A M}

def units (P : Part A M) := factor P.I • (P.weight⁻¹ • P.len)

def scale (P : Part A M) := P.weight * (factor P.I)⁻¹

def Modelled (P : Part A M) (t : ℝ) := Rigid P.tree (P.tree.nodePoint t (units P))

variable [Fintype M] (f : Component T A a p t l g m x a₁ P)
include f

theorem price_pos : 0 < factor P.I :=
  factor_pos (le_trans (by decide : 2 ≤ 5) f.many)

theorem scale_pos : 0 < scale P :=
  mul_pos f.positive (inv_pos.mpr (price_pos f))

theorem lengths_pos (r : Modelled P t) : ∀ i, 0 < units P i := by
  intro i
  apply lt_of_le_of_ne _ ((rigid_pure r).2 i).symm
  exact mul_nonneg (price_pos f).le (mul_nonneg (inv_pos.mpr f.positive).le (f.arms i).1)

theorem tip_vector [Fintype J] (h₀ : Frozen T A a p t l g) : A.coords p (g a₁.root) - p (a m) = l a₁.key • start P.tree t := by
  have h := (f.aligned f.base P.start).2.1
  rw [show P.tree.parent P.start = none from start_parent _,f.first_site,
    show P.align m g none = g (leaf m) by rfl, f.length,mul_comm,mul_smul] at h
  rwa [h₀.toFixed.placed,A.at_coords] at h

variable [Fintype J]

theorem mark_vector (h : Frozen T A a p t l g) (d : separated A p g) (i : P.I) :
    p (a (P.name i)) - p (a m) = scale P • P.tree.leaf t (units P) i := by
  have val := fixed_mark (f.normalize h d).toFixed (some i)
  change P.weight⁻¹ • (p (a (P.name i)) - p (a m)) =
    P.tree.leaf t (P.weight⁻¹ • P.len) i at val
  rw [units,map_smul,Pi.smul_apply,←val,smul_smul,
    show scale P * factor P.I = P.weight by
      rw [scale,mul_assoc,inv_mul_cancel₀ (price_pos f).ne',mul_one],
    smul_inv_smul₀ f.positive.ne']

end Sector

end Assembly

end
end Oct.Lattice
