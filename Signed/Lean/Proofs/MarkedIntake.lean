import MarkedUncapped

/-! An initial arbitrary-scale straight drawing gives an admissible
unit competitor. The tree, its signs, colours and shape parameter are
unchanged and all original marked displacements are retained. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor Oct.Margin Oct.Lattice
variable {V M J : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {O : XY} {Y : Tree.Node M J → T.Pt}

theorem intake (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (pos : Positive T.faces (dev p))
    (place : ∀ i, Y (leaf i) = T.atLabel (a i))
    (coords : ∀ i, T.coords p (Y i) = O + A.nodePoint s l i)
    (edge : ∀ e, ∃ γ, T.StraightEdge p (Y (A.parent e)) (Y (some e)) γ)
    (lo : 0 ≤ s) (hi : s ≤ 1) (nn : ∀ e, 0 ≤ l e)
    (one : 0 < ∑ e, l e) (high : ∑ e, l e ≤ alpha * plain T.faces (anchors T a) p) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (b : Option M ↪ W) (q : W → XY) (Z : Tree.Node M J → U.Pt),
      Fintype.card W ≤ Fintype.card V ∧ Frozen A U b q s ((∑ e, l e)⁻¹ • l) Z ∧
      (∀ i, q (b i) = (∑ e, l e)⁻¹ • (p (a i)-O)) ∧ 1 ≤ alpha * plain U.faces (anchors U b) q ∧
      (∀ i j, (∑ e, l e)⁻¹ * T.oct p (T.atLabel (a i)) (T.atLabel (a j)) ≤
        U.oct q (U.atLabel (b i)) (U.atLabel (b j))) ∧
      (∀ i j, (∑ e, l e)⁻¹ * bottle (labelDist T.faces (dev p)) (T.idx (a i)) (T.idx (a j)) ≤
        bottle (labelDist U.faces (dev q)) (U.idx (b i)) (U.idx (b j))) ∧
      Positive U.faces (dev q) ∧ ∀ i, N (q i) ≤ 1 := by
  have gap : Gap (Fintype.card M) := by
    obtain ⟨b,h,test⟩ := Oct.Margin.five
    exact ⟨b,h,fun g v n => test g v (n.trans small)⟩
  have lift (e) : ∃ γ, Strand T p (Y (A.parent e)) (Y (some e)) γ := by
    obtain ⟨u,h⟩ := edge e
    exact ⟨u,h.start,h.finish,h.cont,h.line⟩
  have w := initial (pos.valid T.polygon) place coords lift lo hi nn one high
  obtain ⟨W,dw,fw,U,b,q,Z,card,f,site,level,h,k,cap⟩ := w.freeze_gap many gap
  let c := (∑ e, l e)⁻¹
  have d : Dilate c p (resite p O c) := ⟨O,fun _ => rfl⟩
  have hc : 0<c := inv_pos.mpr one
  refine ⟨W,dw,fw,U,b,q,Z,card,f,site,level,?_,?_,k,cap⟩
  · exact fun i j => (rescale_label T.polygon hc d (T.idx (a i)) (T.idx (a j))).ge.trans (h.dist i j)
  · exact fun i j => (rescale_level T.polygon hc d (T.idx (a i)) (T.idx (a j))).ge.trans (h.bottle i j)

end Oct.Marked
