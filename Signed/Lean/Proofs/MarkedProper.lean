import MarkedRepresent

/-! At any cardinality, a positive representative may be selected
at fixed type when no terminal edge vanishes. The second alternative
exhibits a positive representative with strictly fewer labels. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Arbor Oct.Lattice
variable {V M J : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Tree.Node M J → T.Pt}

theorem proper_final (many : 2 ≤ Fintype.card M) (f : Frozen A T a p s l Y)
    (high : 1 ≤ alpha * plain T.faces (anchors T a) p) (tips : Tips A l) :
    (∃ (U : Mesh V) (Z : Tree.Node M J → U.Pt), FlipRun p T.faces U.faces ∧
      Frozen A U a p s l Z ∧ 1 ≤ alpha * plain U.faces (anchors U a) p ∧
      Positive U.faces (dev p) ∧ ∀ i, N (p i) ≤ 1) ∨
    (∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (b : Option M ↪ W) (q : W → XY) (Z : Tree.Node M J → U.Pt),
      Fintype.card W < Fintype.card V ∧ Frozen A U b q s l Z ∧
      1 ≤ alpha * plain U.faces (anchors U b) q ∧ Positive U.faces (dev q)) := by
  have w := (frozen_separate f high tips).uncapped
  by_cases r : SmallerType A T.faces (T.idx ∘ a) p s l (vertices T.faces).card
  · obtain ⟨X,_,_,K,c,y,lt,u,_⟩ := r.pack tips
    obtain ⟨W,dw,fw,U,b,q,Z,le,h,v,pos,_⟩ := u.reduce_tips many tips
    exact Or.inr ⟨W,dw,fw,U,b,q,Z,le.trans_lt lt,h,v,pos⟩
  obtain ⟨U,Z,run,h,v,pos,box,_⟩ := w.represent many tips r
  exact Or.inl ⟨U,Z,run,h,v,pos,box⟩

theorem Separate.freeze (f : Separate A T a p s l Y) (many : 2 ≤ Fintype.card M) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (b : Option M ↪ W) (q : W → XY) (Z : Tree.Node M J → U.Pt),
      Fintype.card W ≤ Fintype.card V ∧ Frozen A U b q s l Z ∧
      (∀ i, q (b i) = p (a i)) ∧ 1 ≤ alpha * plain U.faces (anchors U b) q ∧
      (∀ i j, T.oct p (T.atLabel (a i)) (T.atLabel (a j)) ≤
        U.oct q (U.atLabel (b i)) (U.atLabel (b j))) ∧
      (∀ i j, MST.bottle (labelDist T.faces (dev p)) (T.idx (a i)) (T.idx (a j)) =
        MST.bottle (labelDist U.faces (dev q)) (U.idx (b i)) (U.idx (b j))) ∧
      (∀ i j, T.rho 0 p (T.atLabel (a i)) (T.atLabel (a j)) ≤
        U.rho 0 q (U.atLabel (b i)) (U.atLabel (b j))) ∧
      Positive U.faces (dev q) ∧ (∀ i, N (q i) ≤ 1) ∧ Separate A U b q s l Z := by
  have tips := f.tips many
  obtain ⟨W,dw,fw,U,b,q,Z,le,h,v,pos,box,tr⟩ := f.uncapped.reduce_tips many tips
  have w := frozen_separate h v tips
  exact ⟨W,dw,fw,U,b,q,Z,le,h,fun i => (w.uncapped.terminal i).trans
    (f.uncapped.terminal i).symm,v,tr.dist,tr.toGains.exact f.uncapped w.uncapped,
    tr.smooth,pos,box,w⟩

end Oct.Marked
