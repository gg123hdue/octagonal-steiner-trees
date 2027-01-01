import MarkedLeast
import MarkedLeanerFinal

/-! At the first possible equality cardinality, the signed competitor
can be admitted to the compact family with no preliminary bound on the
positions of auxiliary labels. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor Oct.Margin Oct.Lattice
variable {V M J W : Type} [DecidableEq V] [DecidableEq W] [Fintype M] [Fintype J]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ}

theorem Uncapped.flip (d : Uncapped A T a p s l)
    (no : ¬ Reduced A T.faces (T.idx ∘ a) p s l) :
    ∃ U : Mesh V, Uncapped A U a p s l ∧ Gains T a p U a p ∧
      ¬ Reduced A U.faces (U.idx ∘ a) p s l ∧
        (Positive U.faces (dev p) ∨ ZeroSide U.faces (dev p) ∨ FlatRim U.faces (dev p)) := by
  obtain ⟨B,run,v,alt⟩ := flip_form T.polygon d.valid
  have w := run.thread
  have full (i) : i ∈ vertices B := by rw [←w.same.boundary.same];exact T.full i
  let U : Mesh V := ⟨B,w.same.disk,full⟩
  have tr := Tracks.thread w (T.idx ∘ a)
  refine ⟨U,⟨v,w.earned d.data⟩,⟨tr.dist,tr.bottle⟩,
    fun r => no (r.back (by rw [w.same.boundary.same]) tr),?_⟩
  exact alt.imp_right (fun h => h.imp_right And.right)

theorem Uncapped.freeze_gap [Fintype V] (d : Uncapped A T a p s l)
    (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M)) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (b : Option M ↪ W) (q : W → XY) (Z : Tree.Node M J → U.Pt),
      Fintype.card W ≤ Fintype.card V ∧ Frozen A U b q s l Z ∧
      (∀ i, q (b i) = p (a i)) ∧ 1 ≤ alpha * plain U.faces (anchors U b) q ∧
      Gains T a p U b q ∧ Positive U.faces (dev q) ∧ ∀ i, N (q i) ≤ 1 := by
  obtain ⟨W,dw,fw,U,b,q,le,w,g,no⟩ := d.least (Or.inl gap)
  obtain ⟨X,h,k,least,alt⟩ := w.flip no
  have pos : Positive X.faces (dev q) := by
    rcases alt with pos|zero|flat
    · exact pos
    · exact (least (h.data.zero many gap X.polygon h.valid zero)).elim
    · exact (least (h.data.flat many gap X.polygon h.valid flat)).elim
  have marked (v) (sector : Sector (vertices X.faces) (dev q) v) : ∃ i, b i=v := by
    by_contra! miss
    exact least (h.data.delete_fan many gap pos sector miss)
  obtain ⟨Z,f,box⟩ := h.freeze marked
  exact ⟨W,dw,fw,X,b,q,Z,le,f,fun i => (h.terminal i).trans (d.terminal i).symm,
    h.level,g.trans k,pos,box⟩

end Oct.Marked
