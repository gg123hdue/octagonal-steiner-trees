import BridgeStrand
import BridgeClosure
import BridgeForest
/-! The intrinsic fibres of any weak-limit drawing and the exact edge account. -/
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
open Collapse

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h

omit [Finite W] in
theorem vector (e : M ⊕ J) :
    A.coords p (lift (some e)) - A.coords p (lift (T.parent e)) = T.diff t len e := by
  rw [h.placed,h.placed,add_sub_add_left_eq_sub,T.difference]

theorem distance (e : M ⊕ J) :
    A.oct p (lift (T.parent e)) (lift (some e)) = len e := by
  obtain ⟨γ,g⟩ := h.strands e
  rw [g.exact_cost,N_sub_comm,h.vector]
  change N ((T.sgn e * len e) • Motion.ray t (T.colour e)) = _
  have ab : |T.sgn e|=1 := by
    nlinarith [T.unit e,sq_abs (T.sgn e),abs_nonneg (T.sgn e)]
  rw [N_smul,Motion.ray_unit h.lo h.hi,abs_mul,abs_of_nonneg (h.nonneg _),ab,mul_one,one_mul]

theorem bill : weight (A.oct p) (T.net lift) = ∑ e, len e := by
  rw [T.net_weight]
  exact Finset.sum_congr rfl fun i _ => h.distance i

theorem least : Least (A.oct p) ((Finset.univ.image home).image (asPoint A.faces)) (T.net lift) := by
  refine ⟨A.polygon.travel _,?_,?_⟩
  · intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hj
    rw [← h.labels a,← h.labels b]
    exact (T.connected lift _).symm.trans (T.connected lift _)
  · rw [h.bill]
    exact h.minimal

def fibres : Fibres M J A.Pt where
  T := T
  mark i := lift (leaf i)
  free j := lift (joint j)
  distinct := by
    intro i j e
    change lift (leaf i)=lift (leaf j) at e
    rw [h.labels,h.labels] at e
    apply home.injective
    apply Subtype.ext
    exact A.at_inj e

omit [Finite W] in
theorem dst (e : M ⊕ J) : h.fibres.dst e = lift (some e) := by
  cases e <;> rfl

omit [Finite W] in
theorem src (e : M ⊕ J) : h.fibres.src e = lift (T.parent e) := by
  simp only [Collapse.Fibres.src,Motion.Tree.parent,fibres]
  cases T.outgoing.symm e <;> rfl

def drawing : Fibres.Drawing h.fibres t where
  length := len
  point := A.coords p
  nonneg := h.nonneg
  contracts e := by
    rw [h.src,h.dst,← h.distance]
    exact A.polygon.dist_zero h.pos _ _
  diff e := by
    rw [h.src,h.dst]
    exact h.vector e

theorem arm_price (e : M ⊕ J) :
    A.oct p (h.fibres.src e) (h.fibres.dst e) = len e := by
  rw [h.src,h.dst,h.distance]

omit [Finite W] in
theorem arm_path (e : M ⊕ J) :
    ∃ u, Strand A p (h.fibres.src e) (h.fibres.dst e) u := by
  rw [h.src,h.dst]
  exact h.strands e

end Limit

end Oct.Bridge.Rooted
