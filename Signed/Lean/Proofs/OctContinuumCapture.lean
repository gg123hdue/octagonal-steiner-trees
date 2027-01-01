import OctContinuum

/-!
Finite augmentation and capture of a minimizing continuum by a finite family of network images.
-/

set_option autoImplicit false
noncomputable section
namespace Oct
open Marked Oct.Lattice Motion.PlaneLift Finset MeasureTheory Metric
open scoped Classical ENNReal

namespace Capture
variable {s t : Finset Plane} {C K : Set Plane}

/-- Every finite set of extra marks in a minimizing continuum costs zero extra. -/
theorem augment (conn : IsConnected C) (sub : ↑s ⊆ C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s)) (ht : ↑t ⊆ C) :
    steiner dist (s ∪ t) = steiner dist s := by
  have cov : ↑(s ∪ t) ⊆ C := by rw [coe_union];exact Set.union_subset sub ht
  have low := Haus.lower conn cov
  rw [opt] at low
  refine le_antisymm ((ENNReal.ofReal_le_ofReal_iff (steiner_nn s)).mp low) ?_
  obtain ⟨_,h,k,_⟩ := plane_attains (s ∪ t)
  exact steiner_tree_le s ⟨_,subset_union_left.trans h,k⟩

/-- The distance projection covers a positive interval using the extra points alone. -/
theorem extra_length (cp : IsCompact C) (non : C.Nonempty) (conn : IsPreconnected K)
    (sub : C ⊆ K) {x : Plane} (xk : x ∈ K) :
    ENNReal.ofReal (infDist x C) ≤ μH[1] (K \ C) := by
  let f := fun y : Plane => infDist y C
  have lip : LipschitzWith 1 f := lipschitz_infDist_pt C
  obtain ⟨y,hy⟩ := non
  have interval : Set.Icc 0 (f x) ⊆ f '' K :=
    (conn.image f lip.continuous.continuousOn).Icc_subset
      ⟨y,sub hy,infDist_zero_of_mem hy⟩ ⟨x,xk,rfl⟩
  have cut : Set.Ioc 0 (f x) ⊆ f '' (K \ C) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := interval ⟨hv.1.le,hv.2⟩
    exact ⟨z,⟨hz,(cp.isClosed.notMem_iff_infDist_pos ⟨y,hy⟩).mpr hv.1⟩,rfl⟩
  have upper := (measure_mono (μ:=μH[1]) cut).trans
    (lip.hausdorffMeasure_image_le zero_le_one _)
  simpa only [hausdorffMeasure_real,Real.volume_Ioc,sub_zero,ENNReal.coe_one,
    ENNReal.one_rpow,one_mul,f] using upper

theorem strict_length (cp : IsCompact C) (non : C.Nonempty) (conn : IsPreconnected K)
    (sub : C ⊂ K) (fin : μH[1] C ≠ ∞) : μH[1] C < μH[1] K := by
  obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset sub
  have pos := (cp.isClosed.notMem_iff_infDist_pos non).mp nx
  by_contra! h
  have bad := extra_length cp non conn sub.1 hx
  rw [measure_sdiff sub.1 cp.isClosed.measurableSet.nullMeasurableSet fin,
    tsub_eq_zero_of_le h] at bad
  exact (ENNReal.ofReal_pos.mpr pos).not_ge bad

/-- One finite test set suffices to rule out all candidates that miss part of C. -/
theorem finite_test (F : Finset (Set Plane)) (C : Set Plane) :
    ∃ t : Finset Plane, ↑t ⊆ C ∧ ∀ K ∈ F, ↑t ⊆ K → C ⊆ K := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert K F _ ih =>
    obtain ⟨t,ht,test⟩ := ih
    by_cases sub : C ⊆ K
    · refine ⟨t,ht,?_⟩
      intro B hb incl
      rcases mem_insert.mp hb with rfl|h
      · exact sub
      exact test _ h incl
    obtain ⟨x,hx,nx⟩ := Set.not_subset.mp sub
    refine ⟨insert x t,by rw [coe_insert]; exact Set.insert_subset hx ht,?_⟩
    intro B hb incl
    rcases mem_insert.mp hb with rfl|h
    · exact (nx (incl (by simp))).elim
    exact test _ h (fun _ m => incl (mem_insert_of_mem m))

/-- A compact minimizer captured on arbitrary finite augmentations is itself a candidate. -/
theorem finite_capture (F : Finset (Set Plane)) (cp : IsCompact C) (conn : IsConnected C)
    (sub : ↑s ⊆ C) (opt : μH[1] C = ENNReal.ofReal (steiner dist s))
    (cover : ∀ T : Finset Plane, s ⊆ T → steiner dist T = steiner dist s →
      ∃ K ∈ F, ↑T ⊆ K ∧ IsPreconnected K ∧ μH[1] K ≤ ENNReal.ofReal (steiner dist s)) :
    C ∈ F := by
  obtain ⟨t,ht,test⟩ := finite_test F C
  obtain ⟨K,m,inc,pc,low⟩ := cover (s ∪ t) subset_union_left (augment conn sub opt ht)
  have subK := test K m (fun _ k => inc (mem_union_right _ k))
  have equal : C = K := by
    refine Set.Subset.antisymm subK ?_
    by_contra miss
    exact (strict_length cp conn.nonempty pc ⟨subK,miss⟩ (by rw [opt];exact ENNReal.ofReal_ne_top)).not_ge
      (low.trans_eq opt.symm)
  rwa [equal]

/-- No separate measure or connectedness hypotheses on the candidate family are required. -/
theorem trace_capture (F : Finset (Set Plane)) (two : 2 ≤ s.card)
    (cp : IsCompact C) (conn : IsConnected C) (sub : ↑s ⊆ C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s))
    (images : ∀ T : Finset Plane, s ⊆ T → steiner dist T = steiner dist s →
      ∃ L : List (Plane × Plane), Network T L ∧ Network (nodes L) L ∧
        weight dist L = steiner dist T ∧ Plane.chords.trace L ∈ F) :
    C ∈ F := by
  apply finite_capture F cp conn sub opt
  intro T hs eq
  obtain ⟨L,n,k,w,m⟩ := images T hs eq
  refine ⟨_,m,?_,Plane.chords.trace_preconnected k,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl|rfl⟩ := n.in_nodes (two.trans (card_le_card hs)) hx
    · exact ⟨_,he,Plane.chords.left _ _⟩
    exact ⟨_,he,Plane.chords.right _ _⟩
  simpa only [w,eq] using Plane.chords.trace_bill L

/-- It suffices to classify the traces of edge-minimal optimal networks. -/
theorem optimal_capture (F : Finset (Set Plane)) (two : 2 ≤ s.card)
    (cp : IsCompact C) (conn : IsConnected C) (sub : ↑s ⊆ C)
    (opt : μH[1] C = ENNReal.ofReal (steiner dist s))
    (images : ∀ T : Finset Plane, s ⊆ T → steiner dist T = steiner dist s →
      ∀ L : List (Plane × Plane), Optimal dist T L → Plane.chords.trace L ∈ F) :
    C ∈ F := by
  apply trace_capture F two cp conn sub opt
  intro T hs eq
  obtain ⟨_,sub',tree,_⟩ := plane_attains T
  obtain ⟨L,k,w⟩ := tree_network tree
  obtain ⟨R,good⟩ := optimal_of_minimum travel (A:=T) (K:=L)
    (fun _ hx _ hy => k _ (sub' hx) _ (sub' hy)) w
  exact ⟨_,good.network,good.connected (fun _ _ ne => dist_pos.mpr ne),good.cost,images T hs eq R good⟩

end Capture
end Oct

#print axioms Oct.Capture.augment
#print axioms Oct.Capture.strict_length
#print axioms Oct.Capture.finite_capture
#print axioms Oct.Capture.trace_capture
#print axioms Oct.Capture.optimal_capture
