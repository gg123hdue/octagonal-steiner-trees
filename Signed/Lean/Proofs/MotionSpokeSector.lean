import MotionSpokeChart
import MarkedRigidSupport

/-! The first rod of a six-point component is joined to each of its
remaining marks within the supporting half-plane at its own root. -/

set_option autoImplicit false
noncomputable section
open Oct.Bridge.Rooted Oct.Lattice.Assembly.Sector
namespace Oct.Motion.Spoke

variable {M J V : Type} [DecidableEq V] [Fintype M] [Fintype J]
    {T : Tree M J} {A : Mesh V} {a : Option M ↪ V}
    {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
    {m : Option M} {x : Node M J} {u : Limb M J} {P : Part A M}

theorem sector_above (f : Component T A a p t l g m x u P)
    (h : Frozen T A a p t l g) (d : separated A p g) (k : Modelled P t) (i : P.I) :
    ∃ H : Form, 0 < H (vec p (a m) (g u.root)) ∧
      Above A p (a m) H (g u.root) (A.atLabel (a (P.name i))) := by
  obtain ⟨H,hj,hl⟩ := Oct.Marked.rigid_support k none
  have zero : P.tree.nodePoint t (units P) (leaf none) = 0 := rfl
  simp only [zero,sub_zero] at hj hl
  exact ⟨H,supported_site f h d i H hj hl⟩

end Oct.Motion.Spoke
