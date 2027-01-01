import MarkedNarrow
import MarkedGains
import MarkedFrozenSeparate

/-! Comparison of equality witnesses under changes of both the
vertex type and the triangulation. At equality every individual
marked bottleneck is forced, including across zero identifications. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor
variable {V M J W X : Type} [DecidableEq V] [DecidableEq W] [DecidableEq X]
  {A : Tree M J} {T : Mesh V} {a : Option M ↪ V}
  {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {U : Mesh W} {b : Option M ↪ W}
  {q : W → XY} {Z : Mesh X} {j : Option M ↪ X} {r : X → XY}

structure MetricGain (T : Mesh V) (a : Option M ↪ V) (p : V → XY)
    (U : Mesh W) (b : Option M ↪ W) (q : W → XY) : Prop extends Gains T a p U b q where
  smooth : ∀ i j, T.rho 0 p (T.atLabel (a i)) (T.atLabel (a j)) ≤
      U.rho 0 q (U.atLabel (b i)) (U.atLabel (b j))

theorem MetricGain.refl (T : Mesh V) (a : Option M ↪ V) (p : V → XY) :
    MetricGain T a p T a p := ⟨Gains.refl _ _ _,fun _ _ => le_rfl⟩

theorem MetricGain.trans (h : MetricGain T a p U b q) (w : MetricGain U b q Z j r) :
    MetricGain T a p Z j r := ⟨h.toGains.trans w.toGains,fun _ _ =>
      (h.smooth _ _).trans (w.smooth _ _)⟩

variable [Fintype M] [Fintype J]

theorem Gains.exact (h : Gains T a p U b q) (d : Uncapped A T a p s l)
    (w : Uncapped A U b q s l) (i j : Option M) :
    MST.bottle (labelDist T.faces (dev p)) (T.idx (a i)) (T.idx (a j)) =
      MST.bottle (labelDist U.faces (dev q)) (U.idx (b i)) (U.idx (b j)) := by
  classical
  have back : plain U.faces (anchors U b) q ≤ plain T.faces (anchors T a) p := by
    apply le_of_mul_le_mul_left _ alpha_pos
    refine ((marked_disk U.polygon w.valid _).trans ?_).trans d.level
    rw [←home_eq]
    exact w.data.cost_le (U.polygon.solid _)
  rw [←home_eq,←home_eq] at back
  exact index_eq (plain_ultra T.polygon p) (plain_ultra U.polygon q)
    (markedHome T a) (markedHome U b) univ h.bottle back i j (mem_univ _) (mem_univ _)

theorem SmallerType.pack [Fintype V] (r : SmallerType A T.faces (T.idx ∘ a) p s l (vertices T.faces).card)
    (tips : Tips A l) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (j : Option M ↪ W) (q : W → XY), Fintype.card W < Fintype.card V ∧
        Uncapped A U j q s l ∧ MetricGain T a p U j q := by
  obtain ⟨B,lt,g,v,b,h,track⟩ := r
  have inj := h.distinct (Piece.safe (.inl ⟨g,v⟩)) tips
  let _ : Nonempty (Label B) := ⟨b none⟩
  obtain ⟨C,y,e,all,lab⟩ := relabel_full B (dev p) (Equiv.refl (Label B))
  let q := fun i => (y i).pt
  let U : Mesh (Label B) := ⟨C,e.polygon g,fun i => all.symm ▸ mem_univ i⟩
  let j : Option M ↪ Label B := ⟨b,inj⟩
  have same : U.idx ∘ j = e.label ∘ b := funext fun i => Subtype.ext (lab (b i)).symm
  obtain ⟨f,u⟩ := h.witness
  have moved : Carried A U.faces (U.idx ∘ j) q s l (e.point ∘ f) := by
    rw [same]
    exact u.index g e
  refine ⟨Label B,inferInstance,inferInstance,U,j,q,?_,
    ⟨e.valid v,⟨⟨_,moved⟩,h.lo,h.hi,h.nonneg,h.one,?_⟩⟩,⟨⟨?_,?_⟩,?_⟩⟩
  · rw [show Fintype.card (Label B) = (vertices B).card from Fintype.card_coe _]
    exact lt.trans_le (card_le_univ _)
  · have sets : stamp (U.idx ∘ j) = (stamp b).image e.label := by
      rw [stamp,stamp,image_image]
      exact congrArg (univ.image ·) same
    rw [sets]
    exact h.value.trans_eq (congrArg (alpha * ·) (e.price_eq g id _).symm)
  · intro i k
    refine (track.dist i k).trans_eq ?_
    change _ = labelDist U.faces (dev q) ((U.idx ∘ j) i) ((U.idx ∘ j) k)
    rw [same]
    exact (e.wire_eq g id _ _).symm
  · intro i k
    refine (track.bottle i k).trans ?_
    change _ ≤ MST.bottle (labelDist U.faces (dev q)) ((U.idx ∘ j) i) ((U.idx ∘ j) k)
    rw [same]
    have x := MST.bott_map (d:=wire C y id) (e:=wire B (dev p) id) e.rev.label
      (fun i j => (e.rev.wire_eq (e.polygon g) id i j).le) (e.label (b i)) (e.label (b k))
    rw [e.lab_inv,e.lab_inv] at x
    exact x
  · intro i k
    refine (track.smooth i k).trans_eq ?_
    change _ = wire U.faces (dev q) (Rounded.ofPlane 0) ((U.idx ∘ j) i) ((U.idx ∘ j) k)
    rw [same]
    exact (e.wire_eq g (Rounded.ofPlane 0) _ _).symm

end Oct.Marked
