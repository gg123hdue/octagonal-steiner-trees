import OctGermJoin

/-! A positive chord patch connects the two exposed limbs without
passing through the collapsed base of either component. -/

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

variable {M J Z : Type} [DecidableEq Z] [Fintype Z] [Fintype M] [Fintype J]
    {T : Motion.Tree M J} {τ : Colour ≃ Colour}
    {e : M ⊕ J} {j : J} {x : Node M J} {m : Option M}
    {u v w : Limb M J} {A : Motion.Mesh Z} {a : Option M ↪ Z}
    {p : Z → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}
    {P Q : Part A M}

omit [Fintype Z] [Fintype J] in
theorem direct (f : Component T A a p t l g m x u P) :
    Spoke.Sight A p (g x) (g u.root) := by
  have k := f.arms P.start
  rw [show P.tree.parent P.start = none from start_parent _,f.origin,f.next] at k
  exact k.2.2.trans (Oct.Rounded.G_sub_comm _ _ _)

omit [Fintype Z] in
theorem patch (h : Frozen T A a p t l g)
    (s : SplitAt T τ A a p t l g m e j u v w P Q)
    (b : SectorPatch T A p t l g j u v) {H : Spoke.Form}
    (hl : 0 < H (vec p (a m) (g u.root))) (hr : 0 < H (vec p (a m) (g v.root))) :
    Above A p (a m) H (g u.root) (g v.root) := by
  have origin : A.coords p (g (joint j)) = p (a m) := by
    have k := same_chart (A:=A) (p:=p) (x:=g (joint j)) (y:=g (leaf m)) s.centre
    rwa [h.toFixed.placed,A.at_coords] at k
  have nx : A.coords p b.x - A.coords p (g (joint j)) ≠ 0 := by
    rw [b.px]
    exact smul_ne_zero b.pos.ne' (smul_ne_zero
      (neg_ne_zero.mpr (T.sgn_ne_zero _)) (Motion.ray_ne_zero _ _))
  have ny : A.coords p b.y - A.coords p (g (joint j)) ≠ 0 := by
    rw [b.py]
    exact smul_ne_zero b.pos.ne' (smul_ne_zero
      (neg_ne_zero.mpr (T.sgn_ne_zero _)) (Motion.ray_ne_zero _ _))
  obtain ⟨rx,hx⟩ := intermediate (direct s.first) b.ax origin nx hl
  obtain ⟨ry,hy⟩ := intermediate (direct s.second) b.ay origin ny hr
  exact (forward (converse rx) hl hx).trans ((forward b.chord hx hy).trans (forward ry hy hr))

end Oct.Lattice.Assembly.Sector
