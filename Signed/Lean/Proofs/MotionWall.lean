import MotionSelection
import MotionInterlace

/-! A piecewise linear cut supported on one chosen geodesic.
The development is injective on the entire zero set, including
the case of a label fan with more than one turn. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {n : ℕ} {p : V → XY}

theorem sweep_cont (T : Mesh V) (w : V → ℝ) : Continuous (T.sweep w) :=
  continuous_finsetSum _ (fun i _ =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal))

namespace Cycle
variable (c : T.Cycle) {a b i j : V} {C : Set T.Pt}
  {hp : Positive T.faces (placement p)}

theorem cut_support {x : T.Pt} (e : T.shares i j) (z : T.sweep (c.cut i j) x = 0) :
    T.supported x i j := by
  obtain ⟨f,hf⟩ := panel_cover x
  rcases balance_zero z with h | ⟨l,r,hl,hr,u,w⟩
  · intro k a b
    exact le_antisymm (le_of_not_gt (fun t => c.cut_nonzero a b (h _ t))) (hf.1 k)
  · exact (c.barred e ⟨f,T.pos_mem hf hl,T.pos_mem hf hr⟩
      (c.cut_positive.mp u) (c.cut_negative.mp w)).elim

theorem cross_trace (h : (T.surface n p hp).Trace (T.atLabel a) (T.atLabel b) C)
    (e : (i,j) ∈ c.edges a b) : ∃ u ∈ C, T.supported u i j := by
  obtain ⟨⟨ai,ib⟩,out,edge⟩ := c.in_edges.mp e
  rcases out with ja | bj
  · have ha := c.cut_positive.mpr (show c.inner j i a from ⟨ja,ai⟩)
    have hb := c.cut_negative.mpr (show c.outer j i b from Or.inr ib)
    obtain ⟨x,hx,eq⟩ := h.intermediate (fun x => -T.sweep (c.cut j i) x)
      (T.sweep_cont _).neg (by rw [T.sweep_label]; linarith) (by rw [T.sweep_label]; linarith)
    have k := c.cut_support (swap_share edge) (neg_eq_zero.mp eq)
    exact ⟨x,hx,fun l u v => k l v u⟩
  · have ha := c.cut_negative.mpr (show c.outer i j a from Or.inl ai)
    have hb := c.cut_positive.mpr (show c.inner i j b from ⟨ib,bj⟩)
    obtain ⟨x,hx,eq⟩ := h.intermediate (T.sweep (c.cut i j)) (T.sweep_cont _)
      (by rw [T.sweep_label]; exact ha.le) (by rw [T.sweep_label];exact hb.le)
    exact ⟨x,hx,c.cut_support edge eq⟩

structure Wall (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p)) (a b : V) where
  ordered : c.r a < c.r b
  active : bottle (T.delta n p) a b = T.delta n p a b
  path : Set T.Pt
  trace : (T.surface n p hp).Trace (T.atLabel a) (T.atLabel b) path
  w : V → ℝ
  left : w a = 0
  right : w b = 0
  pos : ∀ i, c.inner a b i → 0 < w i
  neg : ∀ i, c.outer a b i → w i < 0
  contained : ∀ x, T.sweep w x = 0 → x ∈ path

theorem wall_exists (hp : Positive T.faces (placement p)) (lt : c.r a < c.r b)
    (active : bottle (T.delta n p) a b = T.delta n p a b) :
    Nonempty (c.Wall n p hp a b) := by
  have ne : a ≠ b := fun e => lt.ne (congrArg c.r e)
  obtain ⟨C,t,sub⟩ := T.choose_trace n p hp ne active
  have clear := (T.surface n p hp).clear_if_active active
  have edge : ∀ e ∈ c.edges a b, ∃ q, T.supported q e.1 e.2 ∧
      0 < q.val e.1 ∧ 0 < q.val e.2 ∧ q ∈ C := by
    rintro ⟨i,j⟩ e
    obtain ⟨q,hq,k⟩ := c.cross_trace t e
    obtain ⟨⟨ai,ib⟩,out,_⟩ := c.in_edges.mp e
    have clean (v : V) (eq : q = T.atLabel v) : v = a ∨ v = b :=
      (clear v (by have h := t.onLine _ hq; rw [eq] at h; exact h)).imp (fun u => T.at_inj u) (fun u => T.at_inj u)
    have qi : q ≠ T.atLabel i := by
      intro eq
      rcases clean i eq with h|h <;> subst i <;> omega
    have qj : q ≠ T.atLabel j := by
      intro eq
      rcases clean j eq with h|h <;> subst j <;> unfold outer at out <;> omega
    have pos := nonzero_ends k qi qj
    exact ⟨q,k,pos.1,pos.2,hq⟩
  obtain ⟨w,u,v,positive,negative,nz,zeros⟩ :=
    c.point_weights (P:=(· ∈ C)) lt t.left t.right edge
  refine ⟨lt,active,C,t,w,u,v,positive,negative,fun x e => ?_⟩
  exact all_zeros (T.trace_convex n p hp ne active t sub) t.left t.right ne nz zeros e

namespace Wall
variable {c} (w : c.Wall n p hp a b)

include w in
theorem distinct : a ≠ b := fun h => w.ordered.ne (congrArg c.r h)

def zero (x : T.Pt) : Prop := T.sweep w.w x = 0

theorem inj : Set.InjOn (T.coords p) {x | w.zero x} := by
  let s := T.surface n p hp
  have pos := s.pos (s.inj.ne w.distinct)
  have line := s.straight_of_clear (s.inj.ne w.distinct) (s.clear_if_active w.active)
  exact (w.trace.dev_inj pos line).mono (fun x e => w.contained x e)

end Wall
end Cycle
end Oct.Motion.Mesh
