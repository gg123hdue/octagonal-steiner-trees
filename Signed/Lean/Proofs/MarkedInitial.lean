import MarkedNormalize
import MarkedReindex

/-! Fix the root at the origin and normalize total length without
placing a prior bound on the locations of unused boundary vertices. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor
variable {V M J : Type} [DecidableEq V] {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {O : XY} {Y : Tree.Node M J → T.Pt}

def resite (p : V → XY) (O : XY) (c : ℝ) : V → XY := fun i => c • (p i - O)

theorem coords_resite (T : Mesh V) (p : V → XY) (O : XY) (c : ℝ) (x : T.Pt) :
    T.coords (resite p O c) x = c • (T.coords p x - O) := by
  change (∑ i ∈ vertices T.faces, x.val i • c • (p i - O)) =
    c • ((∑ i ∈ vertices T.faces, x.val i • p i) - O)
  simp_rw [smul_comm _ c]
  rw [← Finset.smul_sum]
  congr 1
  simp_rw [smul_sub]
  rw [sum_sub_distrib,←Finset.sum_smul,(simplex_point x).2.2,one_smul]

theorem fixed_resite [Finite V]
    (place : ∀ i, Y (leaf i) = T.atLabel (a i))
    (coords : ∀ i, T.coords p (Y i) = O + A.nodePoint s l i)
    (edge : ∀ e, ∃ γ, Strand T p (Y (A.parent e)) (Y (some e)) γ) (c : ℝ) :
    Fixed A T a (resite p O c) s (c • l) Y := by
  have new (i) : T.coords (resite p O c) (Y i) = A.nodePoint s (c • l) i := by
    rw [coords_resite,coords,add_sub_cancel_left,A.node_scale]
  refine ⟨place none,fun i => place (some i),new,?_⟩
  intro e
  obtain ⟨γ,r⟩ := edge e
  have lift : Strand T (resite p O c) (Y (A.parent e)) (Y (some e)) γ := by
    refine ⟨r.start,r.finish,r.cont,?_⟩
    intro t ht
    rw [coords_resite,coords_resite,coords_resite,r.line t ht]
    unfold mix
    module
  rw [strand_cost lift,new,new,A.difference]

variable [Fintype M] [Fintype J]

structure Uncapped (A : Tree M J) (T : Mesh V) (a : Option M ↪ V)
    (p : V → XY) (s : ℝ) (l : M ⊕ J → ℝ) : Prop where
  valid : Valid T.faces (dev p)
  data : Earned A T.faces (T.idx ∘ a) p s l

theorem Uncapped.level (h : Uncapped A T a p s l) :
    1 ≤ alpha * plain T.faces (anchors T a) p := by
  rw [←home_eq];exact h.data.value

theorem Uncapped.terminal (h : Uncapped A T a p s l) (i) :
    p (a i) = A.nodePoint s l (leaf i) := by
  obtain ⟨_,w⟩ := h.data.witness
  exact w.leaf_pos i

theorem initial [Finite V] (valid : Valid T.faces (dev p))
    (place : ∀ i, Y (leaf i) = T.atLabel (a i))
    (coords : ∀ i, T.coords p (Y i) = O + A.nodePoint s l i)
    (edge : ∀ e, ∃ γ, Strand T p (Y (A.parent e)) (Y (some e)) γ)
    (lo : 0 ≤ s) (hi : s ≤ 1) (nn : ∀ e, 0 ≤ l e)
    (one : 0 < ∑ e, l e) (high : ∑ e, l e ≤ alpha * plain T.faces (anchors T a) p) :
    Uncapped A T a (resite p O (∑ e, l e)⁻¹) s ((∑ e, l e)⁻¹ • l) := by
  let c := (∑ e, l e)⁻¹
  have d : Dilate c p (resite p O c) := ⟨O,fun _ => rfl⟩
  have hc : 0<c := inv_pos.mpr one
  refine ⟨d.valid valid,⟨⟨_,Carried.of_fixed (fixed_resite place coords edge c)⟩,lo,hi,
    fun i => mul_nonneg hc.le (nn i),?_,?_⟩⟩
  · simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,inv_mul_cancel₀ one.ne']
  · rw [rescale_price T.polygon hc d,mul_left_comm]
    apply (inv_mul_cancel₀ one.ne').ge.trans
    rw [← home_eq] at high
    exact mul_le_mul_of_nonneg_left high hc.le

end Oct.Marked
