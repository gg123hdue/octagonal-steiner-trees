import OctPeak
import MotionExtremum
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

open Oct.Motion
variable {V : Type} [DecidableEq V] [Fintype V] {D : Complex V}
    {s : Finset (Label D)} {o : Label D} {m j k : ℕ} {x : V → Vec}

omit [DecidableEq V] in
theorem radii_energy (x : V → Vec) : radii x = energy x := by
  unfold radii energy
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  simp [flatten]

theorem reindex_score (b : V ≃ Fin k) (u : vertices D=univ) (h : Polygon D)
    (v : Valid D (dev x)) (c : s.card=m) (ho : o ∈ s) (e : x o.val = 0)
    (small : ∀ i, Lattice.sqLen (x i) ≤ 4) (z : cost D s x ≤ 1) (j : ℕ) :
    trial D s j x ∈ scores (Fin k) m j := by
  let y := x ∘ b.symm
  let g := IsoDisk.of_left (D:=D) (p:=dev x) (p':=dev y) b b.symm
    (fun i _ => b.symm_apply_apply i) (fun i _ => by simp [dev,y])
  have a : vertices (relabel D b) = univ := by
    rw [vertices_relabel,u,image_univ_of_surjective b.surjective]
  refine mem_scores.mpr ⟨_,_,g.label o,⟨g.polygon h,a,
    (card_image_of_injective s g.lab_inj).trans c,mem_image_of_mem _ ho⟩,y,?_,?_⟩
  · refine ⟨⟨⟨?_,g.valid v⟩,(g.steiner_eq h s).le.trans z⟩,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
      intro i
      have sm : (y i).1^2 + (y i).2^2 ≤ 4 := small _
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_le (abs_le.mpr ⟨by nlinarith [sq_nonneg (y i).2],by nlinarith [sq_nonneg (y i).2]⟩)
        (abs_le.mpr ⟨by nlinarith [sq_nonneg (y i).1],by nlinarith [sq_nonneg (y i).1]⟩)
    · change x (b.symm (b o.val))=0
      rwa [b.symm_apply_apply]
  · apply Prod.ext
    · exact congrArg (alpha * ·) (g.price_eq h (Rounded.ofPlane j) s)
    · exact Equiv.sum_comp b.symm (fun i => (x i).1^2 + (x i).2^2)

namespace Index

def tags {M K : Type} [Fintype M] [DecidableEq M] [DecidableEq K]
    (T : Mesh (Labels M K)) : Finset (Label T.faces) := (marked M K).image T.idx

variable {M J K : Type} [Fintype M] [Fintype K] [DecidableEq M] [DecidableEq K]
  (T : Mesh (Labels M K))

omit [Fintype K] in
theorem origin : T.idx (.inl none) ∈ tags T :=
  mem_image_of_mem _ (mem_image_of_mem Sum.inl (mem_univ none))

omit [Fintype K] in
theorem number : (tags T).card=Fintype.card M+1 := by
  have hin : Function.Injective T.idx := fun _ _ e => congrArg Subtype.val e
  unfold tags marked
  rw [card_image_of_injective _ hin,card_image_of_injective _ Sum.inl_injective,
    card_univ,Fintype.card_option]

omit [Fintype K] in
theorem price_eq (j : ℕ) (q : Labels M K → Vec) :
    charge T.faces (tags T) j q = price (T.delta j q) (marked M K) := by
  have a := T.polygon.wire_sym (dev q) (Rounded.ofPlane j)
  refine price_retract (fun i t => a (T.idx i) (T.idx t)) a T.idx Subtype.val
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => rfl)

omit [Fintype K] in
theorem bill_eq (q : Labels M K → Vec) :
    cost T.faces (tags T) q = Layout.bill T q := by
  have e : (tags T).image (asPoint T.faces) = Layout.terminals T := by
    rw [tags,image_image,Layout.terminals,Finset.map_eq_image]
    rfl
  rw [cost,markedS,e]
  rfl

end Index
end Oct.Extremal
