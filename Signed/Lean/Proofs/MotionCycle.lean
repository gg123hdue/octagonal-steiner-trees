import MotionSweep
import MotionForest

/-! A boundary order of an existing triangulation. Its sole planar input
is that the *given mesh edges* do not interleave. A cut by one such edge
therefore separates its two open boundary intervals. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V}

def shares (T : Mesh V) (x y : V) := ∃ f : Face T.faces, x ∈ f.val ∧ y ∈ f.val

omit [Fintype V] in
theorem swap_share {x y : V} (h : T.shares x y) : T.shares y x := by
  obtain ⟨f,a,b⟩ := h
  exact ⟨f,b,a⟩

def supported (T : Mesh V) (z : T.Pt) (i j : V) :=
  ∀ k, k ≠ i → k ≠ j → z.val k = 0

variable (T) in
structure Cycle where
  r : V → ℕ
  inj : Function.Injective r
  bound : ∀ i, r i < Fintype.card V
  nc : ∀ i j k l, T.shares i k → T.shares j l → r i < r j → r j < r k → r k < r l → False

theorem balance_zero {z : T.Pt} {w : V → ℝ} (h : T.sweep w z = 0) :
    (∀ i, 0 < z.val i → w i = 0) ∨
    ∃ i j, 0 < z.val i ∧ 0 < z.val j ∧ 0 < w i ∧ w j < 0 := by
  obtain ⟨_,hz⟩ := panel_cover z
  by_cases m : ∃ i, 0 < z.val i ∧ 0 < w i
  · obtain ⟨i,hi,hw⟩ := m
    right
    by_contra bad
    have hn : ∀ j, 0 ≤ w j * z.val j := by
      intro j
      rcases (hz.1 j).eq_or_lt with k|k
      · rw [← k, mul_zero]
      · exact mul_nonneg (le_of_not_gt (fun u => bad ⟨i,j,hi,k,hw,u⟩)) k.le
    exact (mul_pos hw hi).not_ge ((Finset.single_le_sum
      (f := fun j => w j * z.val j) (fun j _ => hn j) (Finset.mem_univ i)).trans_eq h)
  · left
    have hn : ∀ j, w j * z.val j ≤ 0 := by
      intro j
      rcases (hz.1 j).eq_or_lt with k|k
      · rw [← k, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt (fun u => m ⟨j,k,u⟩)) k.le
    intro i hi
    have hle := Finset.single_le_sum (f := fun j => -(w j * z.val j))
      (fun j _ => neg_nonneg.mpr (hn j)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at hle
    unfold sweep at h
    exact (mul_eq_zero.mp (le_antisymm (hn i) (by linarith))).resolve_right hi.ne'

namespace Cycle
variable (c : T.Cycle)

def inner (x z i : V) := c.r x < c.r i ∧ c.r i < c.r z
def outer (x z i : V) := c.r i < c.r x ∨ c.r z < c.r i

def cut (x z i : V) : ℝ :=
  if c.r x < c.r i ∧ c.r i < c.r z then 1 else
    if c.r i < c.r x ∨ c.r z < c.r i then -1 else 0

theorem cut_positive {x z i : V} : 0 < c.cut x z i ↔ c.inner x z i := by
  unfold cut inner
  split_ifs <;> norm_num <;> omega

theorem cut_negative {x z i : V} : c.cut x z i < 0 ↔ c.outer x z i := by
  unfold cut outer
  split_ifs <;> norm_num <;> omega

theorem cut_nonzero {x z i : V} (hi : i ≠ x) (hj : i ≠ z) : c.cut x z i ≠ 0 := by
  have := c.inj.ne hi
  have := c.inj.ne hj
  unfold cut
  split_ifs <;> norm_num; omega

theorem barred {x z i j : V} (edge : T.shares x z) (h : T.shares i j)
    (a : c.inner x z i) (b : c.outer x z j) : False := by
  rcases b with b|b
  · exact c.nc j x i z (swap_share h) edge b a.1 a.2
  · exact c.nc x i z j edge h a.1 a.2 b

theorem through (n : ℕ) (p : V → XY) {x z i j : V} (edge : T.shares x z)
    (a : c.inner x z i) (b : c.outer x z j) :
    ∃ v, T.between n p (T.atLabel i) (T.atLabel j) v ∧ T.supported v x z := by
  obtain ⟨v,k,e⟩ := T.sweep_zero n p (c.cut x z) i j (c.cut_positive.mpr a) (c.cut_negative.mpr b)
  obtain ⟨f,hf⟩ := panel_cover v
  refine ⟨v,k,?_⟩
  rcases balance_zero e with h | ⟨l,r,hl,hr,u,w⟩
  · intro l hi hj
    exact le_antisymm (le_of_not_gt (fun t => c.cut_nonzero hi hj (h l t))) (hf.1 l)
  · exact (c.barred edge ⟨f,T.pos_mem hf hl,T.pos_mem hf hr⟩
      (c.cut_positive.mp u) (c.cut_negative.mp w)).elim

def edges (x z : V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => c.inner x z e.1 ∧ c.outer x z e.2 ∧ T.shares e.1 e.2)

theorem in_edges {x z i j : V} : (i,j) ∈ c.edges x z ↔
    c.inner x z i ∧ c.outer x z j ∧ T.shares i j := by
  simp [edges]

def second (x i : V) := if c.r i < c.r x then c.r i + Fintype.card V else c.r i

theorem second_inj (x : V) : Function.Injective (c.second x) := by
  intro i j h
  have := c.bound i
  have := c.bound j
  apply c.inj
  unfold second at h
  split_ifs at h <;> omega

theorem monotone (x z : V) : Decreasing c.r (c.second x) (c.edges x z) := by
  rintro ⟨i,j⟩ e ⟨k,l⟩ f h
  obtain ⟨⟨xi,iz⟩,jout,ij⟩ := c.in_edges.mp e
  obtain ⟨⟨xk,kz⟩,lout,kl⟩ := c.in_edges.mp f
  change c.r i < c.r k at h
  change c.second x l ≤ c.second x j
  have := c.bound l
  by_contra! bad
  unfold second at bad
  rcases jout with jx|zj <;> rcases lout with lx|zl
  · exact c.nc j l i k (swap_share ij) (swap_share kl) (by split_ifs at bad; omega)
      (by omega) h
  · split_ifs at bad <;> omega
  · exact c.nc l i k j (swap_share kl) ij (by omega) h (by omega)
  · exact c.nc i k j l ij kl h (by omega) (by split_ifs at bad <;> omega)

theorem forced_point (n : ℕ) (p : V → XY) {x z i j : V} (e : (i,j) ∈ c.edges x z) :
    ∃ v, T.between n p (T.atLabel x) (T.atLabel z) v ∧ T.supported v i j := by
  obtain ⟨⟨xi,iz⟩,jout,ij⟩ := c.in_edges.mp e
  rcases jout with jx|zj
  · obtain ⟨v,h,k⟩ := c.through n p (i:=x) (j:=z) (swap_share ij) ⟨jx,xi⟩ (Or.inr iz)
    exact ⟨v,h,fun l a b => k l b a⟩
  · obtain ⟨v,h,k⟩ := c.through n p (i:=z) (j:=x) ij ⟨iz,zj⟩ (Or.inl xi)
    exact ⟨v,T.between_rev n p h,k⟩

end Cycle
end Oct.Motion.Mesh
