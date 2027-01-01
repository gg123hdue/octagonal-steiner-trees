import BridgeMinimum
import OctSymmetry
/-! Changing the physical orientation of a positive marked disk preserves every intrinsic quantity and all legitimate local comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)

variable {W M J : Type} [DecidableEq W] {D : Complex W} {A : Motion.Mesh W}
variable {p : W → V} {F : V → V} {T : Topology M J}
variable {home : Option M ≃ Label A.faces} {lift : Node M J → A.Pt} {z : Node M J → V}

namespace Rotate
variable (move : Move F)
include move

theorem cont : Continuous F := by
  induction move with
  | base => exact continuous_id
  | rot _ ih =>
    unfold cw
    fun_prop
  | ref _ ih =>
    unfold mirror
    fun_prop

theorem sum (s : Finset W) (a : W → ℝ) (p : W → V) :
    ∑ i ∈ s, a i • F (p i) = F (∑ i ∈ s, a i • p i) := by
  induction s using Finset.induction_on with
  | empty => simp [move.zero_eq]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,move.add_eq,move.scalar,ih]

theorem at_point (p : W → V) (x : Point D) :
    (develop D (dev (F ∘ p)) x).pt = F ((develop D (dev p) x).pt) :=
  sum move (vertices D) x.val p

theorem positive (h : Positive D (dev p)) : Positive D (dev (F ∘ p)) := by
  intro a b ab x hx y hy eq
  have e := congrArg Plane.pt eq
  rw [at_point move,at_point move] at e
  obtain ⟨g,_,left,_⟩ := move.inverse
  exact h a b ab x hx y hy (congrArg Plane.mk (left.injective e))

omit [DecidableEq W] in
theorem unit (h : UnitMesh D (dev p)) : UnitMesh D (dev (F ∘ p)) := by
  refine ⟨h.size,?_⟩
  intro i j e
  change N (F (p i)-F (p j)) = 1
  rw [←move.sub,move.norm]
  exact h.unit _ _ e

theorem distance (p : W → V) (x y : Point D) :
    dist (develop D (dev (F ∘ p)) x) (develop D (dev (F ∘ p)) y) =
      dist (develop D (dev p) x) (develop D (dev p) y) := by
  rw [Plane.dist_def,Plane.dist_def,at_point move,at_point move,←move.sub,move.norm]

theorem metric (poly : Polygon D) (p : W → V) :
    pathDist D (dev (F ∘ p)) = pathDist D (dev p) := by
  funext x y
  apply le_antisymm
  · have h := (poly.joined (dev p) x y).rescale
      (develop D (dev (F ∘ p))) (show (0:ℝ)<1 by norm_num)
      (by intro a b;rw [distance move,one_mul])
    rw [one_mul] at h
    exact h
  · have h := (poly.joined (dev (F ∘ p)) x y).rescale
      (develop D (dev p)) (show (0:ℝ)<1 by norm_num)
      (by intro a b;rw [distance move,one_mul])
    rw [one_mul] at h
    exact h

theorem price (poly : Polygon D) (s : Finset (Label D)) (p : W → V) :
    plain D s (F ∘ p) = plain D s p := by
  have h : labelDist D (dev (F ∘ p)) = labelDist D (dev p) := by
    funext i j
    rw [labelDist,labelDist,metric move poly]
  rw [plain,plain,h]

theorem length (poly : Polygon D) (s : Finset (Label D)) (p : W → V) :
    cost D s (F ∘ p) = cost D s p := by
  rw [cost,cost,markedS,markedS,metric move poly]

theorem prior (poly : Polygon D) {n : ℕ} (small : ¬Violation D (dev p) id alpha n) :
    ¬Violation D (dev (F ∘ p)) id alpha n := by
  rintro ⟨s,card,bad⟩
  change cost D s (F ∘ p) < alpha * plain D s (F ∘ p) at bad
  rw [price move poly,length move poly] at bad
  exact small ⟨s,card,bad⟩

theorem regular (h : Regular T A p home lift z) : Regular T A (F ∘ p) home lift (F ∘ z) := by
  refine ⟨positive move h.pos,h.labels,h.interior,?_,?_⟩
  · intro x
    change (develop A.faces (dev (F ∘ p)) (lift x)).pt=F (z x)
    rw [at_point move,←h.placed x]
    rfl
  · intro e
    obtain ⟨u,trace⟩ := h.straight e
    refine ⟨u,trace.start,trace.finish,trace.cont,?_,trace.clear⟩
    intro t ht
    have key (x : A.Pt) : A.coords (F ∘ p) x = F (A.coords p x) := at_point move p x
    rw [key,key,key,trace.line _ ht,Motion.mix,Motion.mix,move.add_eq,move.scalar,move.scalar]

theorem optimum (h : Optimum A p) : Optimum A (F ∘ p) := by
  obtain ⟨G,m,inv,_⟩ := move.inverse
  have c : Continuous (fun y : W → V => G ∘ y) :=
    continuous_pi fun i => (cont m).comp (continuous_apply i)
  have near := c.tendsto (F ∘ p)
  rw [show G ∘ F ∘ p=p from funext fun i => inv (p i)] at near
  filter_upwards [near.eventually h] with y hy ok
  have cmp := hy (positive m ok)
  rw [length m A.polygon,price m A.polygon] at cmp
  rw [length move A.polygon,price move A.polygon]
  exact cmp

end Rotate

end Oct.Bridge.Rooted
