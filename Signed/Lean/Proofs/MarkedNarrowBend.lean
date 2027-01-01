import MarkedNarrow
import MarkedBendTest

/-! Flat boundary reduction in both intrinsic metrics. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {D R Q : Complex V} {w : Finset V} {n : ℕ}

theorem Swap.narrow (h : Swap R {w} Q (dev p)) (g : Solid (R ∪ {w}) (dev p))
    (k : Solid (R ∪ Q) (dev p)) (new : chordal Q (dev p) (Rounded.ofPlane 0))
    (step : Narrow A (R ∪ Q) p s l n) : Narrow A (R ∪ {w}) p s l n := by
  intro c d
  obtain ⟨u,hu⟩ := h.toQ.replace h.cover.subset
  obtain ⟨v,hv⟩ := h.toP.replace h.cover.symm.subset
  let e := h.vertices_eq
  let b := rename e ∘ c
  have short {E : Type} [PseudoMetricSpace E] (r : Plane → E) (i j : Label (R ∪ Q)) :
      wire (R ∪ {w}) (dev p) r (rename e.symm i) (rename e.symm j) ≤
      wire (R ∪ Q) (dev p) r i j := by
    have y := (hv.short (single_chord _ _ r)
      ((k (asPoint _ i) (asPoint _ j)).changeDev (r ∘ develop _ (dev p)))).2
    rw [hv.label e.symm,hv.label e.symm] at y
    exact y
  have tr : Passage (R ∪ {w}) (R ∪ Q) p c b :=
    ⟨Tracks.via (rename e.symm) (short id) (fun _ => rfl),
      fun i j => short (Rounded.ofPlane 0) (b i) (b j)⟩
  obtain ⟨f,u'⟩ := d.witness
  have down := tr.earned g k d ⟨_,u'.move u (fun _ => hu.label e _) (fun _ => hu.dev _)
    (fun j => (hu.short new ((g (f (A.parent j)) (f (some j))).changeDev _)).2)⟩
  exact (step b down).back tr

theorem narrow_flat (many : 2 ≤ Fintype.card M)
    (tips : Tips A l) (g : Polygon D) (ok : Valid D (dev p))
    (flat : FlatRim D (dev p)) : Narrow A D p s l (vertices D).card := by
  obtain ⟨i,j,v,h,r,u,hu,e⟩ := flat
  obtain ⟨L,R,cut⟩ := g.fork h r
  obtain ⟨ij,iv,jv⟩ := three_distinct (i:=i) (j:=j) (k:=v) (g.card _ h) rfl
  have bend : Bend (dev p) i j v u := ⟨ij,iv,jv,hu,e⟩
  have left := cut.left.piece (by simp [iv]) cut.sub.1 ok
  have right := cut.right.piece (by simp [jv]) cut.sub.2 ok
  have seam := cut.seam (dev p)
  have solid := seam.solid left.solid right.solid
  have alt := (Fork.cover_arms L R i j v).solid cut.arms_cover solid
  have eq : D = (L ∪ R) ∪ {tri i j v} := by rw [cut.cover];ext;simp
  subst D
  apply (cut.swap_bend bend).narrow (g.solid _) alt bend.test_chord
  apply Narrow.cover _ solid (Fork.cover_arms L R i j v) cut.arms_cover
  exact seam.sections many tips left right (cut.shorter jv) (cut.swap.shorter iv)

end Oct.Marked
