import OctUnitBill

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J]
    {A : Tree M J} {T : Mesh (Space M 0)} {p : Space M 0 → XY}
    {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}

theorem install (h : Perfect A T (marks M 0) p) (size : Fintype.card M = 5)
    (mode : s = 0 ∨ s = 1) (f : Frozen A T (marks M 0) p s l Y) :
    ∃ Z, Source A T (factor M • p) (allMarks T) Z 0 s (factor M • l) := by
  have many : 2 ≤ Fintype.card M := by omega
  have positive := factor_pos many
  have costEq := full_cost h many
  have priceEq := full_price h
  have full : univ.image (allMarks T).toEmbedding = univ :=
    image_univ_of_surjective (allMarks T).surjective
  have pos := h.2.2.1
  have ordered : A.Drawing T (allMarks T).toEmbedding (factor M • p) 0 s (factor M • l) :=
    (f.toFixed.drawing h.1).scale _
  obtain ⟨nn,one⟩ := Tree.scale_budget _ positive.le f.nonneg f.one
  have clear : Clear T.faces univ (factor M • p) := by
    have card := cardinal T (marks M 0)
    rw [anchors_all] at card
    exact fixed_clear_six pos (by omega) (positive.trans_eq priceEq.symm)
      (costEq.trans priceEq.symm).le
  have weak := Limit.of_drawing ordered pos f.lo f.hi nn
    (by rw [full,costEq,one]) (by rw [full];exact clear)
  obtain ⟨yes,inside,st⟩ := weak.regular many
    (by rw [full,one,priceEq])
  refine ⟨ordered.lift,mode,by omega,yes,⟨pos,weak.labels,inside,weak.placed,st⟩,
    h.2.1,(one.trans costEq.symm).le,?_,bill_optimal h many⟩
  rintro ⟨L,_,e⟩
  exact (Oct.marked_disk T.polygon (pos.valid T.polygon) L).not_gt e

theorem installed (h : Perfect A T (marks M 0) p) (size : Fintype.card M = 5)
    (mode : s = 0 ∨ s = 1) (f : Frozen A T (marks M 0) p s l Y) :
    Rigid A (A.nodePoint s (factor M • l)) ∧ ∀ e, 0 < (factor M • l) e := by
  obtain ⟨Z,g⟩ := install h size mode f
  have d := (g.equality ((full_cost h (by omega)).trans (full_price h).symm).le).2
  exact ⟨by simpa only [zero_add] using d,g.positive⟩

end Oct.FixedType
