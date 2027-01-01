import MarkedEqCap
import MarkedBendEarn
import MarkedFlipRun
import OctSeparation

/-! Positive representatives at fixed signed type in the first
attaining cardinality. We retain the ordered sequence of limit flips.
There is no claim that all triangulations of the initial weak polygon
were already positive. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Margin Oct.Lattice Oct.Arbor
variable {V M J : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {T : Mesh V} {a : Option M ↪ V} {Y : Tree.Node M J → T.Pt}

theorem leaner_gap (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M))
    (f : Frozen A T a p s l Y) (high : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (no : ¬ Leaner A T a p s l) :
    ∃ (U : Mesh V) (Z : Tree.Node M J → U.Pt), FlipRun p T.faces U.faces ∧
      Frozen A U a p s l Z ∧ 1 ≤ alpha * plain U.faces (anchors U a) p ∧
      Positive U.faces (dev p) ∧ ∀ i, N (p i) ≤ 1 := by
  obtain ⟨B,run,v,alt⟩ := flip_form T.polygon f.valid
  have w := run.thread
  have full (i) : i ∈ vertices B := by rw [←w.same.boundary.same];exact T.full i
  let U : Mesh V := ⟨B,w.same.disk,full⟩
  have choice : Earned A U.faces (U.idx ∘ a) p s l := w.earned (frozen_earned f high)
  have least : ¬ Reduced A U.faces (U.idx ∘ a) p s l := by
    intro red
    have r : Reduced A T.faces (T.idx ∘ a) p s l :=
      red.back (by rw [w.same.boundary.same]) (Tracks.thread w _)
    exact no (r.leaner gap f)
  have pos : Positive U.faces (dev p) := by
    rcases alt with pos | zero | ⟨_,flat⟩
    · exact pos
    · exact (least (choice.zero many gap U.polygon v zero)).elim
    · exact (least (choice.flat many gap U.polygon v flat)).elim
  obtain ⟨Z,z⟩ := choice.witness
  have frozen : Frozen A U a p s l Z :=
    ⟨z.to_fixed,f.lo,f.hi,f.nonneg,f.one,v,f.cap⟩
  have level : 1 ≤ alpha * plain U.faces (anchors U a) p := by
    rw [←home_eq]
    exact choice.value
  exact ⟨U,Z,run,frozen,level,pos,frozen_box frozen many gap level pos least⟩

theorem leaner_final (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y) (high : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (no : ¬ Leaner A T a p s l) :
    ∃ (U : Mesh V) (Z : Tree.Node M J → U.Pt), FlipRun p T.faces U.faces ∧
      Frozen A U a p s l Z ∧ 1 ≤ alpha * plain U.faces (anchors U a) p ∧
      Positive U.faces (dev p) ∧ ∀ i, sqLen (p i) < 4 := by
  have gap : Gap (Fintype.card M) := by
    obtain ⟨b,h,test⟩ := Oct.Margin.five
    exact ⟨b,h,fun g v n => test g v (n.trans small)⟩
  obtain ⟨U,Z,run,h,v,k,bound⟩ := leaner_gap many gap f high no
  refine ⟨U,Z,run,h,v,k,fun i => (N_sq_bounds _).1.trans_lt ?_⟩
  nlinarith [N_nonneg (p i),bound i]

end Oct.Marked
