import MotionRays
import MotionLocal
import MotionRegion

/-! The three walls of a prospective triangle cut out a closed cell.
Its old-boundary points all lie on the specified walls. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth Oct.MST Filter
open scoped Topology
namespace Oct.Motion.Mesh
variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)}
  {a b c : V} {x y : T.Pt} {o : T.Cycle}

theorem pos_label {w : V → ℝ} (h : 0 < T.sweep w x) :
    ∃ i, 0 < x.val i ∧ 0 < w i := by
  by_contra! bad
  apply h.not_ge
  refine Finset.sum_nonpos (fun i _ => ?_)
  rcases (nn x i).eq_or_lt with e|e
  · rw [← e,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (bad _ e) e.le

theorem neg_label {w : V → ℝ} (h : T.sweep w x < 0) :
    ∃ i, 0 < x.val i ∧ w i < 0 := by
  by_contra! bad
  apply h.not_ge
  refine Finset.sum_nonneg (fun i _ => ?_)
  rcases (nn x i).eq_or_lt with e|e
  · rw [← e,mul_zero]
  exact mul_nonneg (bad _ e) e.le

namespace Cycle

structure Sector (o : T.Cycle) (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p))
    (a b c : V) where
  base : o.Wall n p hp a c
  left : o.Wall n p hp a b
  right : o.Wall n p hp b c
  lenL : T.delta n p a b = T.delta n p a c
  lenR : T.delta n p b c = T.delta n p a c

namespace Sector
variable (g : o.Sector n p hp a b c)

def K : Set T.Pt := {x | 0 ≤ T.sweep g.base.w x ∧
  T.sweep g.left.w x ≤ 0 ∧ T.sweep g.right.w x ≤ 0}

def E : Set T.Pt := {x | g.base.zero x ∨ g.left.zero x ∨ g.right.zero x}

include g in
theorem nonzero : area (p a) (p b) (p c) ≠ 0 := by
  have pos : 0 < T.delta n p a c := (T.surface n p hp).pos (T.at_inj.ne g.base.distinct)
  apply unit_det n pos
  · rw [Oct.Rounded.G_sub_comm,g.left.length,g.lenL]
  · rw [Oct.Rounded.G_sub_comm,g.base.length]
  · rw [sub_sub_sub_cancel_right,g.right.length,g.lenR]

def tile : Tile := ⟨p a,p b,p c,g.nonzero⟩

theorem compact : IsCompact g.K := by
  exact (IsClosed.inter (isClosed_le continuous_const (T.sweep_cont _)) (IsClosed.inter
    (isClosed_le (T.sweep_cont _) continuous_const)
    (isClosed_le (T.sweep_cont _) continuous_const))).isCompact

theorem strict (h : x ∈ g.K) (e : x ∉ g.E) :
    0 < T.sweep g.base.w x ∧ T.sweep g.left.w x < 0 ∧ T.sweep g.right.w x < 0 :=
  ⟨lt_of_le_of_ne h.1 (fun u => e (Or.inl u.symm)),
    lt_of_le_of_ne h.2.1 (fun u => e (Or.inr (Or.inl u))),
    lt_of_le_of_ne h.2.2 (fun u => e (Or.inr (Or.inr u)))⟩

theorem room (h : x ∈ g.K) (e : x ∉ g.E) : g.K ∈ 𝓝 x := by
  obtain ⟨a,b,c⟩ := g.strict h e
  filter_upwards [continuousAt_const.eventually_lt (T.sweep_cont _).continuousAt a,
    (T.sweep_cont _).continuousAt.eventually_lt continuousAt_const b,
    (T.sweep_cont _).continuousAt.eventually_lt continuousAt_const c] with y u v w
  exact ⟨u.le,v.le,w.le⟩

theorem labels {i : V} (h : T.atLabel i ∈ g.K) : i = a ∨ i = b ∨ i = c := by
  change 0 ≤ T.sweep _ _ ∧ T.sweep _ _ ≤ 0 ∧ T.sweep _ _ ≤ 0 at h
  simp only [sweep_label] at h
  have u : ¬o.outer a c i := fun k => h.1.not_gt (g.base.neg _ k)
  have v : ¬o.inner a b i := fun k => h.2.1.not_gt (g.left.pos _ k)
  have w : ¬o.inner b c i := fun k => h.2.2.not_gt (g.right.pos _ k)
  unfold inner outer at *
  have e : o.r i = o.r a ∨ o.r i = o.r b ∨ o.r i = o.r c := by omega
  exact e.imp (fun t => o.inj t) (fun t => t.imp (fun u => o.inj u) (fun u => o.inj u))

theorem interior (ex : T.ExactSides o) (h : x ∈ g.K) (e : x ∉ g.E) : T.Interior x := by
  obtain ⟨u,v,w⟩ := g.strict h e
  constructor
  · intro i eq
    subst x
    rcases g.labels h with rfl|rfl|rfl
    · exact e (Or.inl g.base.ray.first)
    · exact e (Or.inr (Or.inl g.left.ray.last))
    · exact e (Or.inl g.base.ray.last)
  · intro i j ne side mem
    obtain ⟨l,hl,pl⟩ := pos_label u
    obtain ⟨m,hm,pm⟩ := neg_label v
    obtain ⟨r,hr,pr⟩ := neg_label w
    have only (k : V) (hk : 0 < x.val k) : o.r k = o.r i ∨ o.r k = o.r j := by
      have hk' : k ∈ ({i,j}:Finset V) :=
        Classical.byContradiction fun bad => hk.ne' (mem.2.1 k bad)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk'
      exact hk'.imp (congrArg o.r) (congrArg o.r)
    have a₁ := only _ hl
    have a₂ := only _ hm
    have a₃ := only _ hr
    have b₁ := g.base.sign_positive pl
    have b₂ := g.left.sign_negative pm
    have b₃ := g.right.sign_negative pr
    have link := (ex _ _ ne).mp side
    have := o.bound c
    have := o.bound i
    have := o.bound j
    have := g.left.ordered
    have := g.right.ordered
    unfold inner outer Number.Near at *
    omega

end Sector
end Cycle
end Oct.Motion.Mesh
