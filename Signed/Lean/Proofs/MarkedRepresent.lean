import MarkedAdvance
import MarkedNarrowSide
import MarkedNarrowBend
import MarkedNarrowTrim
import MarkedFlipRun
import MarkedLeast

/-! Positive representatives at arbitrary cardinality, under positivity
of just the prescribed terminal edges. All comparisons point back to
the input diagram and use the very same signed tree. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Arbor Oct.Lattice
open scoped Classical
variable {V M J : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ}

theorem Uncapped.represent (w : Uncapped A T a p s l)
    (many : 2 ≤ Fintype.card M) (tips : Tips A l)
    (no : ¬ SmallerType A T.faces (T.idx ∘ a) p s l (vertices T.faces).card) :
    ∃ (U : Mesh V) (Z : Tree.Node M J → U.Pt), FlipRun p T.faces U.faces ∧
      Frozen A U a p s l Z ∧ 1 ≤ alpha * plain U.faces (anchors U a) p ∧
      Positive U.faces (dev p) ∧ (∀ i, N (p i) ≤ 1) ∧ MetricGain T a p U a p := by
  obtain ⟨B,run,v,alt⟩ := flip_form T.polygon w.valid
  have h := run.thread
  have full (i) : i ∈ vertices B := by rw [←h.same.boundary.same];exact T.full i
  let U : Mesh V := ⟨B,h.same.disk,full⟩
  have e : Uncapped A U a p s l := ⟨v,h.earned w.data⟩
  have tr := Passage.thread h (T.idx ∘ a)
  have low : ¬ SmallerType A U.faces (U.idx ∘ a) p s l (vertices U.faces).card := by
    intro r
    apply no
    rw [h.same.boundary.same]
    exact r.back tr
  have pos : Positive U.faces (dev p) := by
    rcases alt with pos|zero|⟨_,flat⟩
    · exact pos
    · exact (low (narrow_zero many tips U.polygon v zero _ e.data)).elim
    · exact (low (narrow_flat many tips U.polygon v flat _ e.data)).elim
  have marked (q) (sector : Sector (vertices U.faces) (dev p) q) : ∃ i, a i=q := by
    by_contra! miss
    exact low (e.data.narrow_fan many tips pos sector miss)
  obtain ⟨Z,f,box⟩ := e.freeze marked
  exact ⟨U,Z,run,f,e.level,pos,box,⟨⟨tr.dist,tr.bottle⟩,tr.smooth⟩⟩

theorem Uncapped.reduce_tips (w : Uncapped A T a p s l)
    (many : 2 ≤ Fintype.card M) (tips : Tips A l) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (b : Option M ↪ W) (q : W → XY) (Z : Tree.Node M J → U.Pt),
      Fintype.card W ≤ Fintype.card V ∧ Frozen A U b q s l Z ∧
      1 ≤ alpha * plain U.faces (anchors U b) q ∧ Positive U.faces (dev q) ∧
      (∀ i, N (q i) ≤ 1) ∧ MetricGain T a p U b q := by
  let P := fun n : ℕ => ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
    (b : Option M ↪ W) (q : W → XY), Fintype.card W = n ∧
    Uncapped A U b q s l ∧ MetricGain T a p U b q
  have self : P (Fintype.card V) := ⟨V,inferInstance,inferInstance,T,a,p,rfl,w,MetricGain.refl _ _ _⟩
  have some : ∃ n, P n := ⟨_,self⟩
  obtain ⟨W,dw,fw,U,b,q,eq,h,up⟩ := Nat.find_spec some
  have no : ¬ SmallerType A U.faces (U.idx ∘ b) q s l (vertices U.faces).card := by
    intro red
    obtain ⟨X,dx,fx,K,c,r,lt,y,g⟩ := red.pack tips
    exact Nat.find_min some (lt.trans_eq eq) ⟨X,dx,fx,K,c,r,rfl,y,up.trans g⟩
  obtain ⟨K,Z,_,f,v,pos,box,z⟩ := h.represent many tips no
  exact ⟨W,dw,fw,K,b,q,Z,eq.trans_le (Nat.find_min' some self),f,v,pos,box,up.trans z⟩

end Oct.Marked
