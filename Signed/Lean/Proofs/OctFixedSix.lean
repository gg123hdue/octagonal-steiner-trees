import OctLatticeFixed
import OctLatticeSimilarity

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 155000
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

/-- The classification on the normalized compact domain. No assumption
about the number of unmarked labels or noncollapsed faces is needed. -/
theorem fixed_six (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y)
    (h : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    Fintype.card M = 5 ∧ (s = 0 ∨ s = 1) ∧ (∀ e, 0 < l e) ∧
      Rigid A (A.nodePoint s (factor M • l)) ∧
      Lattice.Assembly.Single ((anchors T a).image (fun i => dev p i.val)) ∧
      ∀ i j : Option M, i ≠ j →
        bottle (base T p) (a i) (a j) = (factor M)⁻¹ := by
  have m := Lattice.Assembly.fixed_model (A:=A) (T:=T) (a:=a) (p:=p) (s:=s) (l:=l) (Y:=Y)
    (tidy_of_small (A:=A) many small) many small f h
  refine ⟨m.1,m.2.1,m.2.2.1,m.2.2.2,?_,?_⟩
  · exact Lattice.Assembly.fixed_single (A:=A) (T:=T) (a:=a) (p:=p) (s:=s) (l:=l) (Y:=Y)
      (tidy_of_small (A:=A) many small) many small f h
  · intro i j ne
    exact equal_levels (A:=A) (T:=T) (a:=a) (p:=p) (s:=s) (l:=l) (Y:=Y)
      (tidy_of_small (A:=A) many small) many small f h i j ne

end Oct.FixedType