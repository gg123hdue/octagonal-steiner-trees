import OctRelabelling
import MarkedLeaner
import Mathlib.Logic.Equiv.Set

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [DecidableEq M] [Fintype J] [Fintype V]

abbrev Space (M : Type) (k : ℕ) := Labels M (Fin k)
abbrev marks (M : Type) (k : ℕ) := chosen M (Fin k)

omit [DecidableEq M] in
theorem enumerate (a : Option M ↪ V) :
    ∃ k : ℕ, ∃ f : V ≃ Space M k,
    Fintype.card M + 1 + k = Fintype.card V ∧ ∀ i, f (a i) = marks M k i := by
  let A := Set.range a
  let k := Fintype.card {v // v ∉ A}
  let e : Space M k ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective a a.injective)
      (Fintype.equivFin {v // v ∉ A}).symm).trans
      (Equiv.sumCompl (fun v => v ∈ A))
  have em (i) : e (marks M k i) = a i := rfl
  refine ⟨k,e.symm,?_,?_⟩
  · simpa [Space,Labels,Fintype.card_sum,Fintype.card_option] using Fintype.card_congr e
  · intro i
    rw [← em]
    exact e.symm_apply_apply _

theorem relabel_weak (T : Mesh V) (a : Option M ↪ V) (p : V → XY) :
    ∃ k : ℕ, Fintype.card M + 1 + k = Fintype.card V ∧
    ∃ (U : Mesh (Space M k)) (q : Space M k → XY),
    Nonempty (Renamed T a p U (marks M k) q) := by
  obtain ⟨k,f,size,m⟩ := enumerate a
  let q := p ∘ f.symm
  let h := IsoDisk.of_left (D:=T.faces) (p:=dev p) (p':=dev q)
    f f.symm (fun i _ => f.symm_apply_apply i)
    (fun i _ => congrArg (dev p) (f.symm_apply_apply i))
  have all (i) : i ∈ vertices (relabel T.faces f) := by
    rw [vertices_relabel]
    exact mem_image.mpr ⟨_, T.full (f.symm i),f.apply_symm_apply i⟩
  exact ⟨k,size,⟨_,h.polygon T.polygon,all⟩,q,⟨⟨h,m⟩⟩⟩

omit [Fintype M] [DecidableEq M] [Fintype V] in
theorem bott_idx (T : Mesh V) (p : V → XY) (i j : V) :
    bottle (labelDist T.faces (dev p)) (T.idx i) (T.idx j) =
      bottle (base T p) i j :=
  le_antisymm (bott_map T.idx (fun _ _ => le_rfl) i j)
    (bott_map Subtype.val (fun _ _ => le_rfl) (T.idx i) (T.idx j))

end Oct.FixedType
