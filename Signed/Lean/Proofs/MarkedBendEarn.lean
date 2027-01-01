import MarkedZeroEarn
import MarkedBendTest

/-! Cut at the middle vertex of the flattened boundary face.
Replacement first splits the two consecutive boundary segments.
The unit price then selects one polygonal arm. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Margin
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {i j v : V} {t u : ℝ} {l : M ⊕ J → ℝ}
  {D B L R P Q : Complex V} {a : Option M → Label D}

theorem Covers.equal_reduce (h : Covers D B) (k : Covers B D)
    (g : Solid B (dev p)) (d : Earned A D a p t l)
    (step : ∀ b, Earned A B b p t l → Reduced A B b p t l) : Reduced A D a p t l := by
  let b := fun i => (⟨(a i).val,k.vert (a i).property⟩ : Label B)
  have full := h.solid k g
  have f : ∃ u, Carried A B b p t l u := by
    obtain ⟨f,u⟩ := d.witness
    exact ⟨_,u.move k.up (fun _ => rfl) (fun _ => same_development _ rfl)
      (fun e => (k.short (f:=Rounded.ofPlane 0)
        ((full (f (A.parent e)) (f (some e))).changeDev _)).2)⟩
  exact (step b (h.earned full g (fun _ => rfl) d f)).back
    (card_le_card h.vert) (Tracks.cover h g (fun _ => rfl))

theorem Swap.equal_reduce (h : Swap R P Q (dev p)) (g : Solid (R ∪ P) (dev p))
    (k : Solid (R ∪ Q) (dev p)) (old : chordal P (dev p) id)
    (new : chordal Q (dev p) (Rounded.ofPlane 0))
    {c : Option M → Label (R ∪ P)} (d : Earned A (R ∪ P) c p t l)
    (step : ∀ b, Earned A (R ∪ Q) b p t l → Reduced A (R ∪ Q) b p t l) :
    Reduced A (R ∪ P) c p t l := by
  obtain ⟨u,hu⟩ := h.toQ.replace h.cover.subset
  obtain ⟨v,hv⟩ := h.toP.replace h.cover.symm.subset
  let e := h.vertices_eq
  let b := rename e ∘ c
  have short (i j : Label (R ∪ Q)) :
      labelDist (R ∪ P) (dev p) (rename e.symm i) (rename e.symm j) ≤
      labelDist (R ∪ Q) (dev p) i j := by
    have y := (hv.short old (k (asPoint _ i) (asPoint _ j))).2
    rw [hv.label e.symm,hv.label e.symm] at y
    exact y
  obtain ⟨f,w⟩ := d.witness
  have f' : Carried A (R ∪ Q) b p t l (u ∘ f) :=
    w.move u (fun _ => hu.label e _) (fun _ => hu.dev _) (fun j =>
      (hu.short new ((g (f (A.parent j)) (f (some j))).changeDev _)).2)
  have val := price_pull (a:=c) (b:=b) g k (rename e.symm) (fun _ => rfl) short
  exact (step b ⟨⟨_,f'⟩,d.lo,d.hi,d.nonneg,d.one,d.value.trans
    (mul_le_mul_of_nonneg_left val alpha_pos.le)⟩).back
      (by rw [e]) (Tracks.via (rename e.symm) short (fun _ => rfl))

theorem Earned.flat (d : Earned A D a p t l) (many : 2 ≤ Fintype.card M)
    (gap : Gap (Fintype.card M)) (g : Polygon D) (ok : Valid D (dev p))
    (flat : FlatRim D (dev p)) : Reduced A D a p t l := by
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
  apply (cut.swap_bend bend).equal_reduce (g.solid _) alt (single_chord _ _ _) bend.test_chord d
  intro b u'
  apply Covers.equal_reduce (Fork.cover_arms L R i j v) cut.arms_cover solid u'
  intro c d'
  apply seam.reduce many gap left right _ _ d'
  · rw [union_vertices,←cut.support]
    exact cut.shorter jv
  · rw [union_vertices,←cut.support]
    exact cut.swap.shorter iv

end Oct.Marked
