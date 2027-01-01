import MarkedInitial

/-! Comparison of marked quantities across arbitrary vertex types.
Every comparison is made on the original ordered terminal index set. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.MST Oct.Arbor Oct.Margin
variable {V M J W X : Type} [DecidableEq V] [DecidableEq W] [DecidableEq X]
  {A : Tree M J} {T : Mesh V} {a m : Option M ↪ V}
  {p : V → XY} {s t : ℝ} {l : M ⊕ J → ℝ} {U : Mesh W} {b : Option M ↪ W}
  {q : W → XY} {Z : Mesh X} {j : Option M ↪ X} {r : X → XY}

structure Gains (T : Mesh V) (a : Option M ↪ V) (p : V → XY)
    (U : Mesh W) (b : Option M ↪ W) (q : W → XY) : Prop where
  dist : ∀ i j, T.oct p (T.atLabel (a i)) (T.atLabel (a j)) ≤
      U.oct q (U.atLabel (b i)) (U.atLabel (b j))
  bottle : ∀ i j, MST.bottle (labelDist T.faces (dev p)) (T.idx (a i)) (T.idx (a j)) ≤
      MST.bottle (labelDist U.faces (dev q)) (U.idx (b i)) (U.idx (b j))

theorem Gains.refl (T : Mesh V) (a : Option M ↪ V) (p : V → XY) :
    Gains T a p T a p := ⟨fun _ _ => le_rfl,fun _ _ => le_rfl⟩

theorem Gains.trans (h : Gains T a p U b q) (w : Gains U b q Z j r) :
    Gains T a p Z j r := ⟨fun _ _ => (h.dist _ _).trans (w.dist _ _),
      fun _ _ => (h.bottle _ _).trans (w.bottle _ _)⟩

variable [Fintype M] [Fintype J]

def IndexSafe (T : Mesh V) (a : Option M ↪ V) (p : V → XY) :=
  Gap (Fintype.card M) ∨
    ∀ i j, i ≠ j → 0 < T.oct p (T.atLabel (a i)) (T.atLabel (a j))

theorem Reduced.pack [Fintype V] (r : Reduced A T.faces (T.idx ∘ m) p t l)
    (cond : IndexSafe T m p) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (U : Mesh W)
      (j : Option M ↪ W) (q : W → XY), Fintype.card W < Fintype.card V ∧
        Uncapped A U j q t l ∧ Gains T m p U j q := by
  obtain ⟨B,lt,g,v,b,h,track⟩ := r
  have inj : Function.Injective b := by
    rcases cond with gap | sep
    · exact h.injective (Piece.reserve (.inl ⟨g,v⟩) (by simpa using gap))
    intro i j eq
    by_contra ne
    have pos : 0 < labelDist B (dev p) (b i) (b j) := (sep i j ne).trans_le (track.dist _ _)
    rw [eq] at pos
    exact pos.ne ((g.travel _).refl _).symm
  let _ : Nonempty (Label B) := ⟨b none⟩
  obtain ⟨C,y,e,all,lab⟩ := relabel_full B (dev p) (Equiv.refl (Label B))
  let q := fun i => (y i).pt
  let U : Mesh (Label B) := ⟨C,e.polygon g,fun i => all.symm ▸ mem_univ i⟩
  let j : Option M ↪ Label B := ⟨b,inj⟩
  have same : U.idx ∘ j = e.label ∘ b := funext fun i => Subtype.ext (lab (b i)).symm
  obtain ⟨f,u⟩ := h.witness
  have moved : Carried A U.faces (U.idx ∘ j) q t l (e.point ∘ f) := by
    rw [same]
    exact u.index g e
  refine ⟨Label B,inferInstance,inferInstance,U,j,q,?_,
    ⟨e.valid v,⟨⟨_,moved⟩,h.lo,h.hi,h.nonneg,h.one,?_⟩⟩,⟨?_,?_⟩⟩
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

end Oct.Marked
