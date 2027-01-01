import BridgeStar
import BridgeTwigs
import MarkedBoundaryLimit
/-! Intrinsic labels are never interior to a weak-limit arm. Every contracted junction has a full interior chart. -/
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


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → Site} {home : Option M ↪ Label A.faces}
variable {lift : Node M J → A.Pt} {O : Site} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

namespace Limit

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h


theorem centre (hx : Nonempty (h.fibres.Centres x)) : A.Interior x := by
  by_contra out
  obtain ⟨n,ne,s⟩ := limit_wall (h.nonmark hx) out h.pos
  exact ne (h.no_wall hx n s)

theorem junction (j : J) : A.Interior (lift (joint j)) := h.centre ⟨⟨j,rfl⟩⟩

theorem ends (many : 2 ≤ Fintype.card M) (e : M ⊕ J) :
    A.Interior (lift (T.parent e)) ∨ A.Interior (lift (some e)) := by
  obtain ⟨j,root⟩ := station_exists T many
  obtain ⟨a,rfl⟩ := T.outgoing.surjective e
  rcases a with _|⟨i,b⟩
  · right
    rw [show T.outgoing none = .inr j from root]
    exact h.junction j
  · left
    change A.Interior (lift (T.parent (T.child i b)))
    rw [parent_child]
    exact h.junction i

theorem avoid (link : Joins h.bonds e x y) (path : Strand A p x y u)
    (pos : 0 < A.oct p x y) (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (i : W) : u s ≠ A.atLabel i := by
  intro eq
  have m : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have on : A.oct p x (A.atLabel i) + A.oct p (A.atLabel i) y = A.oct p x y := by
    rw [← eq,path.left m,path.right m]
    ring
  rcases h.no_other link pos i on with ⟨a,_⟩|⟨a,_⟩
  · have k := path.left m
    rw [eq,a,show A.oct p x x=0 from (A.polygon.travel _).refl _] at k
    exact (mul_pos hs.1 pos).ne k
  · have k := path.right m
    rw [eq,a,show A.oct p y y=0 from (A.polygon.travel _).refl _] at k
    exact (mul_pos (sub_pos.mpr hs.2) pos).ne k

theorem actual (link : Joins h.bonds e x y)
    (ends : A.Interior x ∨ A.Interior y) (path : Strand A p x y u) :
    A.StraightEdge p x y u := by
  by_cases same : x=y
  · subst y
    have inner := ends.elim id id
    refine ⟨path.start,path.finish,path.cont,path.line,?_⟩
    intro s hs
    have eq := path.left (a:=s) ⟨hs.1.le,hs.2.le⟩
    rw [show A.oct p x x=0 from (A.polygon.travel _).refl _,mul_zero] at eq
    rwa [←(A.polygon.dist_zero h.pos _ _).mp eq]
  exact limit_clear path (h.avoid link path (h.metric _ _ same)) ends h.pos

theorem wires (many : 2 ≤ Fintype.card M) (e : M ⊕ J) :
    ∃ u, A.StraightEdge p (lift (T.parent e)) (lift (some e)) u := by
  obtain ⟨u,k⟩ := h.strands e
  exact ⟨u,h.actual (e:=e) (.inl (by rw [bonds,h.src,h.dst])) (h.ends many e) k⟩

theorem toward (hx : Nonempty (h.fibres.Centres x)) (e : h.fibres.Arm x) :
    ∃ u, A.StraightEdge p x (h.far x e) u := by
  obtain ⟨u,k⟩ := h.arc e
  exact ⟨u,h.actual (h.arm e).1 (.inl (h.centre hx)) k⟩

end Limit

end Oct.Bridge.Rooted
