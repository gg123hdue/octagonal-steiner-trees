import MotionSpokeTree
import OctLatticeSectorScale

/-! Original unscaled sites of a component. Translate at the marked
apex, then undo normalization once for all nodes of the signed tree. -/

set_option autoImplicit false
noncomputable section
open Oct.Bridge.Rooted Oct.Lattice.Assembly Oct.Lattice.Assembly.Sector
namespace Oct.Motion.Spoke

variable {M J V : Type} [DecidableEq V] [Fintype M] [Fintype J]
    {T : Tree M J} {A : Mesh V} {a : Option M ↪ V}
    {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
    {m : Option M} {x : Node M J} {u : Limb M J} {P : Part A M}

variable (f : Component T A a p t l g m x u P)
include f

omit [Fintype J] in
theorem sector_line (e : P.I ⊕ P.K) :
    Sight A p (P.align m g (P.tree.parent e)) (P.align m g (some e)) :=
  (f.aligned f.base e).2.2.trans (Oct.Rounded.G_sub_comm _ _ _)

theorem sector_arm (h : Frozen T A a p t l g) :
    Sight A p (A.atLabel (a m)) (g u.root) := by
  have line := sector_line f P.start
  rw [show P.tree.parent P.start = none from start_parent _,f.first_site,
    show P.align m g none = g (leaf m) from rfl,h.toFixed.placed] at line
  exact line

theorem scaled_site (h : Frozen T A a p t l g) (d : separated A p g)
    (i : Node P.I P.K) :
    vec p (a m) (P.align m g i) = scale P • P.tree.nodePoint t (units P) i := by
  let w := f.normalize h d
  have same : A.coords (P.focus a m p) (P.align m g i) -
      A.coords (P.focus a m p) (A.atLabel (a m)) =
      P.weight⁻¹ • (A.coords p (P.align m g i) - A.coords p (A.atLabel (a m))) :=
    (P.focus_dilate a m p).diff _ _
  have zero : P.focus a m p (a m) = 0 := by simp [Part.focus]
  rw [A.at_coords,A.at_coords,zero,sub_zero,w.toFixed.coords] at same
  rw [units,scaled_node,same,smul_smul,
    show scale P * Oct.FixedType.factor P.I = P.weight by
      rw [scale,mul_assoc,inv_mul_cancel₀ (price_pos f).ne',mul_one],
    smul_inv_smul₀ f.positive.ne']
  rfl

theorem supported_site (h : Frozen T A a p t l g) (d : separated A p g)
    (i : P.I) (H : Form)
    (hj : ∀ j, 0 < H (P.tree.nodePoint t (units P) (joint j)))
    (hl : ∀ v, 0 ≤ H (P.tree.nodePoint t (units P) (leaf v))) :
    0 < H (vec p (a m) (g u.root)) ∧
      Above A p (a m) H (g u.root) (A.atLabel (a (P.name i))) := by
  have inner (j : P.K) : 0 < H (vec p (a m) (P.align m g (joint j))) := by
    rw [scaled_site f h d,map_smul,smul_eq_mul]
    exact mul_pos (scale_pos f) (hj j)
  have ends (v : Option P.I) : 0 ≤ H (vec p (a m) (P.align m g (leaf v))) := by
    rw [scaled_site f h d,map_smul,smul_eq_mul]
    exact mul_nonneg (scale_pos f).le (hl v)
  have both := tree_above (le_trans (by decide : 2 ≤ 5) f.many) (sector_line f)
    inner ends (some i)
  change 0 < H (vec p (a m) (P.align m g (some P.start))) ∧
    Above A p (a m) H (P.align m g (some P.start)) (g (leaf (P.name i))) at both
  rw [f.first_site,h.toFixed.placed] at both
  exact both

end Oct.Motion.Spoke
