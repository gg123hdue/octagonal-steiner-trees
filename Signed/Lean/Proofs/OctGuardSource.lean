import OctGuardReady

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J]
    {A : Tree M J} {T : Mesh (Space M 0)} {p : Space M 0 → XY}
    {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}

theorem live_source (many : 6 ≤ Fintype.card M) (h : Perfect A T (marks M 0) p)
    (mode : s = 0 ∨ s = 1) (f : Frozen A T (marks M 0) p s l Y)
    (tips : Tips A l) : Source A T (factor M • p) (allMarks T) Y 0 s (factor M • l) := by
  have low : 2 ≤ Fintype.card M := by omega
  have pos := factor_pos low
  have live := visit_live many f h.2.2.2.1 h.1 tips
  have costEq := full_cost h low
  have one := (Tree.scale_budget _ pos.le f.nonneg f.one).2
  refine ⟨mode,by omega,fun i => mul_pos pos (live.full i),
    ⟨h.2.2.1,?_,live.inner,?_,?_⟩,h.2.1,(one.trans costEq.symm).le,?_,bill_optimal h low⟩
  · exact f.toFixed.placed
  · intro i
    rw [T.coords_scale,f.toFixed.coords,A.node_scale,zero_add]
  · intro e
    obtain ⟨u,k⟩ := live.edges e
    refine ⟨u,k.start,k.finish,k.cont,?_,k.clear⟩
    intro t ht
    rw [T.coords_scale,T.coords_scale,T.coords_scale,k.line _ ht]
    unfold mix
    rw [smul_add,smul_comm (factor M),smul_comm (factor M) t]
  · rintro ⟨L,_,e⟩
    exact (Oct.marked_disk T.polygon (h.2.2.1.valid T.polygon) L).not_gt e

theorem impossible (many : 6 ≤ Fintype.card M) (h : Perfect A T (marks M 0) p)
    (mode : s = 0 ∨ s = 1) (f : Frozen A T (marks M 0) p s l Y)
    (tips : Tips A l) : False := by
  have u := live_source many h mode f tips
  have k := (u.equality ((full_cost h (by omega)).trans (full_price h).symm).le).1
  omega

end Oct.FixedType.Barrier