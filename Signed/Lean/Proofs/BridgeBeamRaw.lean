import BridgeCutExact
import MarkedNormalize
/-! Translate each split root to zero and normalize its component alone. No Euclidean cap is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

open Oct.Extremal (Dilate)
open Finset
variable {c : ℝ} {q : V → XY}

theorem cut_scale_oct (A : Motion.Mesh V) (hc : 0 < c) (h : Dilate c p q) (x y : A.Pt) :
    A.oct q x y = c * A.oct p x y := by
  refine le_antisymm ((A.polygon.joined (dev p) x y).rescale _ hc ?_)
    ((le_inv_mul_iff₀ hc).mp ((A.polygon.joined (dev q) x y).rescale _ (inv_pos.mpr hc) ?_))
  · intro u v
    change dist (develop A.faces (dev q) u) (develop A.faces (dev q) v) ≤ _
    rw [Plane.dist_def,h.diff,N_smul,abs_of_pos hc]
    exact le_rfl
  · intro u v
    change dist (develop A.faces (dev p) u) (develop A.faces (dev p) v) ≤ _
    rw [Plane.dist_def,(h.rev hc).diff,N_smul,abs_of_pos (inv_pos.mpr hc)]
    exact le_rfl

theorem cut_scale_rho (A : Motion.Mesh V) (hc : 0 < c) (h : Dilate c p q) (x y : A.Pt) :
    A.rho 0 q x y = c * A.rho 0 p x y := by
  refine le_antisymm ((A.reaches 0 p x y).rescale (A.smooth 0 q) hc ?_)
    ((le_inv_mul_iff₀ hc).mp ((A.reaches 0 q x y).rescale (A.smooth 0 p) (inv_pos.mpr hc) ?_))
  · intro u v
    change G 0 ((develop A.faces (dev q) u).pt - (develop A.faces (dev q) v).pt) ≤ _
    rw [h.diff,G_smul,abs_of_pos hc]
    exact le_rfl
  · intro u v
    change G 0 ((develop A.faces (dev p) u).pt - (develop A.faces (dev p) v).pt) ≤ _
    rw [(h.rev hc).diff,G_smul,abs_of_pos (inv_pos.mpr hc)]
    exact le_rfl

theorem Beam.scale {x y : A.Pt} {s : ℝ} {b : Colour} {r : ℝ}
    (k : Beam A p t x y s b r) (hc : 0 < c) (h : Dilate c p q) :
    Beam A q t x y s b (c*r) := by
  have eq : A.coords q y - A.coords q x = c • (A.coords p y - A.coords p x) := h.diff y x
  refine ⟨mul_nonneg hc.le k.1,?_,?_⟩
  · rw [eq,k.2.1,smul_smul,mul_left_comm]
  · rw [eq,cut_scale_rho A hc h,k.2.2,G_smul,abs_of_pos hc]

theorem Beams.fix (beam : Beams T A p t g l)
    (home : ∀ i, g (leaf i) = A.atLabel (a i))
    (zero : p (a none) = 0) : Fixed T A a p t l g := by
  have step (e) : A.coords p (g (some e)) - A.coords p (g (T.parent e)) =
      T.diff t l e := (beam e).2.1
  refine ⟨home none,fun m => home (some m),?_,?_⟩
  · intro i
    have base : A.coords p (g none) = T.nodePoint t l none := by
      rw [show g none = _ from home none,A.at_coords,zero]
      rfl
    rcases i with _|e
    · exact base
    suffices ∀ d e, T.depth e < d → A.coords p (g (some e)) = T.nodePoint t l (some e)
      from this (T.depth e+1) e (by omega)
    intro d
    induction d with
    | zero => intro e ne;omega
    | succ d ih =>
      intro e small
      have prior : A.coords p (g (T.parent e)) = T.nodePoint t l (T.parent e) := by
        unfold Motion.Tree.parent
        cases k : T.outgoing.symm e with
        | none => exact base
        | some a =>
          obtain ⟨j,b⟩ := a
          exact ih (.inr j) (by have := T.parent_lt k;omega)
      have this := step e
      rw [prior,← T.difference] at this
      exact sub_left_inj.mp this
  · intro e
    rw [(beam e).2.2,step]


end Oct.Bridge.Rooted
