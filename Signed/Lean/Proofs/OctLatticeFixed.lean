import OctLatticeFixedCore
import OctLatticeProtocol
import OctUnitModel

/-!
The two-sided linear maximization recovers the original labelled diagram, conditional on geometric deletion.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Motion (Tree Mesh XY)
open Bridge.Rooted
open FixedType
open Arbor (anchors markedHome home_eq)
open Extremal (plain dev)

variable {M J V : Type} [DecidableEq V] [Fintype M] [DecidableEq M] [Fintype J]
    {T : Mesh V} {a : Option M ↪ V}
    {A : Tree M J} {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ}
    {Y : Node M J → T.Pt}
    {U W : Mesh (Space M 0)} {q z : Space M 0 → XY}

theorem unit_agree (size : Fintype.card M = 5)
    (g : Perfect A U (marks M 0) q) (h : Perfect A W (marks M 0) z) :
    q ∘ marks M 0 = z ∘ marks M 0 := by
  obtain ⟨s,l,Y,m,f⟩ := g.2.2.2.2
  obtain ⟨t,k,Z,n,e⟩ := h.2.2.2.2
  obtain ⟨a,hl⟩ := installed g size m f
  obtain ⟨b,hk⟩ := installed h size n e
  obtain ⟨hs,eq⟩ := rigid_unique m n a b hl hk
  have lengths : l = k := by
    funext i
    exact mul_left_cancel₀ (factor_pos (M:=M) (by omega)).ne' (congrFun eq i)
  funext i
  exact (fixed_mark f.toFixed i).trans ((by rw [hs,lengths] :
    A.nodePoint s l (leaf i) = A.nodePoint t k (leaf i)).trans (fixed_mark e.toFixed i).symm)

variable [Fintype V]

/-- Different coordinates and different signs may have different maximizing
meshes. Their values coincide at the corresponding leaves by signed-tree
uniqueness, before the two-sided linear argument is applied. -/
theorem coordinate (tidy : Tidy A) (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y)
    (h : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (g : Perfect A U (marks M 0) q) : p ∘ a = q ∘ marks M 0 := by
  apply fixed_linear
  intro L
  obtain ⟨W,z,m,le⟩ := improve tidy (Gauge.linear_support L) many small f h
  rw [unit_agree (FixedType.six f h small) g m]
  exact le

/-- Cost-one frozen diagrams with at most six marks. The geometric deletion
hypothesis is deliberately kept explicit. -/
theorem fixed_model (tidy : Tidy A)
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y) (h : 1 ≤ alpha * plain T.faces (anchors T a) p) :
    Fintype.card M = 5 ∧ (s = 0 ∨ s = 1) ∧ (∀ e, 0 < l e) ∧
      Rigid A (A.nodePoint s (factor M • l)) := by
  obtain ⟨U,q,g,_⟩ := improve tidy (Gauge.linear_support 0) many small f h
  obtain ⟨t,k,Z,n,w⟩ := g.2.2.2.2
  have count := FixedType.six f h small
  obtain ⟨b,hk⟩ := installed g count n w
  have pos (e : M ⊕ J) : 0 < k e :=
    pos_of_mul_pos_right (show 0 < factor M * k e from hk e) (factor_pos many).le

  obtain ⟨ts,lk⟩ := fixed_parameters many f w.toFixed pos (coordinate tidy many small f h g)
  rw [ts,lk]
  exact ⟨count,n,pos,b⟩

theorem fixed_single (tidy : Tidy A)
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y) (h : 1 ≤ alpha * plain T.faces (anchors T a) p) :
    Single ((anchors T a).image (fun j => dev p j.val)) := by
  obtain ⟨_,_,_,g⟩ := fixed_model tidy many small f h
  rw [← home_eq]
  apply restored_marks _ g 0 (inv_pos.mpr (factor_pos many))
  intro i
  change p (a i) = _
  rw [fixed_mark f.toFixed,scaled_node,inv_smul_smul₀ (factor_pos many).ne',zero_add]

end Assembly

end
end Oct.Lattice
