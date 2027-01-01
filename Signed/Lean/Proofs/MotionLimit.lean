import MotionScene

/-! Compactness after retriangulation. The source triangulation, labels'
positions, signed tree and positive lengths can all vary. The limit drawing
lies in the fixed target triangulation and may contain zero-length edges. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion.Layout

variable {M J K : Type} [DecidableEq M] [DecidableEq K] [IsEmpty K]
    {T U : Mesh (Labels M K)} {z : Layout M J K}

theorem Regular.push [Finite M] [Finite K] (h : z.Regular T) {F : T.Pt → U.Pt}
    (hf : ∀ i, F (T.atLabel i) = U.atLabel i)
    (dev : ∀ x, U.coords z.p (F x) = T.coords z.p x)
    (small : ∀ x y, U.oct z.p (F x) (F y) ≤ T.oct z.p x y) :
    ∃ w, z.T.Fits U (allLabels U).toEmbedding z.p z.s z.l w := by
  choose u hu using h.straight
  let w : Tree.Scene M J U := (F ∘ h.site,fun e => F ∘ u e)
  refine ⟨w,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact (congrArg F h.root).trans (hf _)
    | some i => exact (congrArg F (h.mark i)).trans (hf _)
  · intro i
    exact (dev _).trans (h.centre_eq i)
  · intro e
    exact (hu e).arm.push dev small

variable [Fintype M] [Fintype J] [Fintype K] {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : Labels M K → XY}

omit [DecidableEq M] [DecidableEq K] [IsEmpty K] [Fintype K] in
theorem length_limit (z : ι → Layout M J K) (L : Ultrafilter ι)
    (ok : ∀ᶠ i in (L : Filter ι), (∑ e, (z i).l e) = 1) :
    ∃ len : M ⊕ J → ℝ, (∀ e, 0 ≤ len e) ∧ (∑ e, len e) = 1 ∧
      Tendsto (fun i => (z i).l) (L : Filter ι) (𝓝 len) := by
  have box : ∀ᶠ i in (L : Filter ι), (z i).l ∈ Set.Icc (0 : M ⊕ J → ℝ) 1 := by
    filter_upwards [ok] with i hi
    refine ⟨fun e => ((z i).positive e).le,fun e => ?_⟩
    exact (Finset.single_le_sum (f:=(z i).l)
      (fun j _ => ((z i).positive j).le) (Finset.mem_univ e)).trans_eq hi
  obtain ⟨len,h,hz⟩ := compact_pick isCompact_Icc box
  have c : Continuous (fun a : M ⊕ J → ℝ => ∑ e, a e) :=
    continuous_finsetSum _ (fun e _ => continuous_apply e)
  exact ⟨len,h.1,tendsto_nhds_unique (((c.tendsto len).comp hz).congr' ok) tendsto_const_nhds,hz⟩

theorem drawing_limit (U : Mesh (Labels M K)) (T : ι → Mesh (Labels M K))
    (z : ι → Layout M J K) (hp : Positive U.faces (Mesh.placement p))
    (hz : Tendsto (fun i => (z i).p) l (𝓝 p))
    (ok : ∀ᶠ i in l, Nonempty ((z i).Regular (T i)) ∧ (∑ e, (z i).l e) = 1 ∧
      ((z i).s = 0 ∨ (z i).s = 1) ∧
      ∃ F : (T i).Pt → U.Pt, (∀ a, F ((T i).atLabel a) = U.atLabel a) ∧
        (∀ x, U.coords (z i).p (F x) = (T i).coords (z i).p x) ∧
        (∀ x y, U.oct (z i).p (F x) (F y) ≤ (T i).oct (z i).p x y)) :
    ∃ (R : Tree M J) (t : ℝ) (len : M ⊕ J → ℝ),
      (t=0 ∨ t=1) ∧ (∀ e, 0 ≤ len e) ∧ (∑ e, len e) = 1 ∧
      Nonempty (R.Drawing U (allLabels U).toEmbedding p 0 t len) := by
  let L := Ultrafilter.of l
  have sub : (L : Filter ι) ≤ l := Ultrafilter.of_le _
  have good := ok.filter_mono sub
  obtain ⟨R,hR⟩ := Tree.freeze L (fun i => (z i).T)
  obtain ⟨len,nn,one,hl⟩ := length_limit z L (good.mono fun i h => h.2.1)
  have pure : ∃ t : ℝ, (t=0 ∨ t=1) ∧ ∀ᶠ i in (L : Filter ι), (z i).s = t := by
    by_cases e : ∀ᶠ i in (L : Filter ι), (z i).s = 0
    · exact ⟨0,Or.inl rfl,e⟩
    have ne := (Ultrafilter.frequently_iff_eventually (f:=L)).mp (not_eventually.mp e)
    exact ⟨1,Or.inr rfl,(good.and ne).mono fun i h => h.1.2.2.1.resolve_left h.2⟩
  obtain ⟨t,edge,ht⟩ := pure
  have hs : Tendsto (fun i => (z i).s) (L : Filter ι) (𝓝 t) :=
    tendsto_const_nhds.congr' (ht.mono fun i e => e.symm)
  refine ⟨R,t,len,edge,nn,one,Tree.drawing_compact hp (hz.mono_left sub) hs hl ?_⟩
  filter_upwards [good,hR] with i g c
  obtain ⟨⟨h⟩,_,_,F,hf,a,b⟩ := g
  obtain ⟨w,f⟩ := h.push hf a b
  exact ⟨w,f.rename c⟩

end Oct.Motion.Layout
