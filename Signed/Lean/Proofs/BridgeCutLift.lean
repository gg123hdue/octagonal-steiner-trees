import BridgeCutJoin
import BridgeCutRay
/-! The binary graft preserves developed displacements, abstract sites and length. -/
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

def Beam (A : Motion.Mesh V) (p : V → XY) (t : ℝ) (x y : A.Pt) (s : ℝ)
    (c : Colour) (r : ℝ) : Prop :=
  0 ≤ r ∧ A.coords p y - A.coords p x = (s * r) • ray t c ∧
    A.rho 0 p x y = G 0 (A.coords p y - A.coords p x)

def Beams (T : Topology M J) (A : Motion.Mesh V) (p : V → XY) (t : ℝ)
    (g : Node M J → A.Pt) (l : M ⊕ J → ℝ) :=
  ∀ e, Beam A p t (g (T.parent e)) (g (some e)) (T.sgn e) (T.colour e) (l e)

namespace Join

variable {N K : Type} {X : Type*}
variable {L : Topology M J} {R : Topology N K} {s : ℝ} {c : Colour}

def points (x y : X) (G : Node M J → X) (H : Node N K → X) :
    Node (Pin M N) (Hub J K) → X
  | none => x
  | some e => graft y (G ∘ some) (H ∘ some) e

variable (r : Ready L R s c) (x y : X) (G : Node M J → X) (H : Node N K → X)

theorem at_left (at_center : G none = y) (e : M ⊕ J) :
    points x y G H ((inside r).parent (left N K e)) = G (L.parent e) := by
  unfold Motion.Tree.parent
  change points _ _ _ _ ((incoming L R (left N K e)).map _) = _
  rw [incoming,graft_left,Function.comp_apply]
  cases L.outgoing.symm e with
  | none => exact at_center.symm
  | some pair => cases pair; rfl

theorem at_right (at_center : H none = y) (e : N ⊕ K) :
    points x y G H ((inside r).parent (right M J e)) = H (R.parent e) := by
  unfold Motion.Tree.parent
  change points _ _ _ _ ((incoming L R (right M J e)).map _) = _
  rw [incoming,graft_right,Function.comp_apply]
  cases R.outgoing.symm e with
  | none => exact at_center.symm
  | some pair => cases pair; rfl

theorem loads [Fintype M] [Fintype J] [Fintype N] [Fintype K] (p : ℝ)
    (l : M ⊕ J → ℝ) (k : N ⊕ K → ℝ) :
    (∑ e, graft p l k e) = p + (∑ e, l e) + (∑ e, k e) := by
  unfold Edge Pin Hub
  simp only [Fintype.sum_sum_type,Fintype.sum_option,graft]
  ring

theorem beams {u v : A.Pt} {d : ℝ} {k : N ⊕ K → ℝ} {h : Node N K → A.Pt}
    (beam : Beam A p t u v s c d)
    (one : Beams L A p t g l) (two : Beams R A p t h k)
    (a : g none = v) (b : h none = v) :
    Beams (inside r) A p t (points u v g h) (graft d l k) := by
  intro e
  rcases cases_on e with rfl|⟨i,rfl⟩|⟨j,rfl⟩
  · exact beam
  · rw [at_left r _ _ _ _ a]
    change Beam A p t (g (L.parent i)) (graft v (g ∘ some) (h ∘ some) (left N K i))
      (graft s L.sgn R.sgn (left N K i))
      (graft c L.colour R.colour (left N K i)) _
    simp only [graft_left,Function.comp_apply]
    exact one i
  · rw [at_right r _ _ _ _ b]
    change Beam A p t (h (R.parent j)) (graft v (g ∘ some) (h ∘ some) (right M J j))
      (graft s L.sgn R.sgn (right M J j))
      (graft c L.colour R.colour (right M J j)) _
    simp only [graft_right,Function.comp_apply]
    exact two j

end Join

end Oct.Bridge.Rooted
