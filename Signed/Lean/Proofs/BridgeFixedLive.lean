import BridgeFixedPrice
import BridgeFixedCompact
import BridgeRegular
import MarkedSight
import OctArrange
/-! From weak fixed-type states back to positive uniform trees, including the original abstract lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

open Oct.Extremal (plain Clear)
open Oct.Arbor (anchors markedHome chosen home_eq)

variable [Finite V]

theorem Fixed.visible (h : Fixed A T a p s l lift) (hp : Positive T.faces (dev p))
    (e : M ⊕ J) : Sight T p (lift (A.parent e)) (lift (some e)) :=
  (Sight.iff_straight hp).mpr (h.tight e).symm

def Fixed.drawing (h : Fixed A T a p s l lift) (hp : Positive T.faces (dev p)) :
    A.Drawing T (markedHome T a) p 0 s l where
  lift := lift
  mark i := by cases i with
    | none => exact h.root
    | some m => exact h.mark m
  developed i := by rw [h.coords,zero_add]
  straight e := by
    obtain ⟨u,k⟩ := h.visible hp e
    exact ⟨u,k.start,k.finish,k.cont,k.line⟩

/-- The precise geometric part of regularity needed for rank, preserving
the fixed signed type. The lifting points are not reselected. -/
structure Live (A : Motion.Tree M J) (T : Motion.Mesh V) (p : V → XY)
    (l : M ⊕ J → ℝ) (lift : Node M J → T.Pt) : Prop where
  pos : Positive T.faces (dev p)
  full : ∀ e, 0 < l e
  inner : ∀ j, T.Interior (lift (joint j))
  edges : ∀ e, ∃ u, T.StraightEdge p (lift (A.parent e)) (lift (some e)) u

variable [Fintype M] [Fintype J]

theorem Frozen.limit (h : Frozen A T a p s l lift)
    (pos : Positive T.faces (dev p)) (minimum : 1 ≤ cost T.faces (anchors T a) p)
    (clean : Clear T.faces (anchors T a) p) :
    Limit A T p (markedHome T a) lift 0 s l :=
  Limit.of_drawing (h.toFixed.drawing pos) pos h.lo h.hi h.nonneg
    (by rw [home_eq,h.one];exact minimum) (by rw [home_eq];exact clean)

theorem Frozen.live (h : Frozen A T a p s l lift)
    (many : 2 ≤ Fintype.card M) (pos : Positive T.faces (dev p))
    (minimum : 1 ≤ cost T.faces (anchors T a) p)
    (clean : Clear T.faces (anchors T a) p)
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p) : Live A T p l lift := by
  obtain ⟨b,c,d⟩ := (h.limit pos minimum clean).regular many
    (by rw [home_eq,h.one];exact level)
  exact ⟨pos,b,c,d⟩

section Layout

variable {K : Type} [DecidableEq M] [DecidableEq K]
  {U : Motion.Mesh (Motion.Labels M K)} {q : Motion.Labels M K → XY}
  {y : Node M J → U.Pt}

theorem Frozen.layout (h : Frozen A U (chosen M K) q s l y)
    (regular : Live A U q l y) :
    ∃ z : Motion.Layout M J K, z.T = A ∧ z.p = q ∧ z.l = l ∧ z.s = s ∧ Nonempty (z.Regular U) := by
  let z : Motion.Layout M J K := ⟨A,l,s,q ∘ Sum.inr,regular.full,h.lo,h.hi⟩
  have at0 : y none = U.atLabel (.inl none) := h.root
  have atM (i : M) : y (some (.inl i)) = U.atLabel (.inl (some i)) := h.mark i
  have eq : z.p=q := by
    funext i
    rcases i with (_|i)|i
    · exact h.toFixed.origin.symm
    · have e := h.coords (some (.inl i))
      rw [atM,U.at_coords] at e
      exact e.symm
    · rfl
  refine ⟨z,rfl,eq,rfl,rfl,⟨y,at0,atM,regular.inner,?_,?_⟩⟩
  · intro j
    rw [eq]
    exact h.coords (joint j)
  · rw [eq]
    exact regular.edges

end Layout

end Oct.Bridge.Rooted
