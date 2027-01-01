import MarkedReduceFan
import MarkedLeaner
import OctIsom

/-! Recover an actual full mesh and an injective terminal indexing
after descent. The developed terminal positions follow from the
unchanged signed tree and edge parameters. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth Oct.Margin Oct.Arbor
open Oct.Lattice
variable {V W M J : Type} [DecidableEq V] [DecidableEq W]
  {A : Tree M J} {p : V → XY} {q : W → XY} {t : ℝ} {l : M ⊕ J → ℝ}
  {D : Complex V} {C : Complex W} {a : Option M → Label D} {f : Tree.Node M J → Point D}
  {T : Mesh V} {m : Option M ↪ V} {Y : Tree.Node M J → T.Pt}

theorem Carried.leaf_pos (u : Carried A D a p t l f) (i) :
    p (a i).val = A.nodePoint t l (leaf i) := by
  have eq := u.coords (leaf i)
  rw [u.mark,develop_vertex] at eq
  exact eq

theorem Carried.index (u : Carried A D a p t l f) (g : Polygon D)
    (e : IsoDisk D C (dev p) (dev q)) :
    Carried A C (e.label ∘ a) q t l (e.point ∘ f) := by
  refine ⟨?_,?_,fun j => (e.metric_le g (Rounded.ofPlane 0) _ _).trans (u.chord j)⟩
  · intro i;rw [Function.comp_apply,u.mark,e.point_lab];rfl
  · intro i;rw [Function.comp_apply,e.develop_point,u.coords]

variable [Fintype M] [Fintype J]

theorem frozen_earned (d : Frozen A T m p t l Y)
    (high : 1 ≤ alpha * plain T.faces (anchors T m) p) :
    Earned A T.faces (T.idx ∘ m) p t l := by
  rw [←home_eq] at high
  exact ⟨⟨_,Carried.of_fixed d.toFixed⟩,d.lo,d.hi,d.nonneg,d.one,high⟩

theorem Reduced.leaner [Fintype V] (r : Reduced A T.faces (T.idx ∘ m) p t l)
    (gap : Gap (Fintype.card M)) (d : Frozen A T m p t l Y) : Leaner A T m p t l := by
  obtain ⟨B,lt,g,v,b,h,track⟩ := r
  have reserve : Reserve B p (Fintype.card (Option M)) :=
    Piece.reserve (.inl ⟨g,v⟩) (by simpa using gap)
  let _ : Nonempty (Label B) := ⟨b none⟩
  obtain ⟨C,y,e,all,lab⟩ := relabel_full B (dev p) (Equiv.refl (Label B))
  let q := fun i => (y i).pt
  let U : Mesh (Label B) := ⟨C,e.polygon g,fun i => all.symm ▸ mem_univ i⟩
  let j : Option M ↪ Label B := ⟨b,h.injective reserve⟩
  have same : U.idx ∘ j = e.label ∘ b := funext fun i => Subtype.ext (lab (b i)).symm
  obtain ⟨f,u⟩ := h.witness
  have moved : Carried A U.faces (U.idx ∘ j) q t l (e.point ∘ f) := by
    rw [same]
    exact u.index g e
  have cap (i : Label B) : sqLen (q i) ≤ 4 := by
    have eq : y i = dev p i.val := by
      have place : y (e.label i).val = dev p i.val := e.place i.val i.property
      rw [lab] at place
      exact place
    change sqLen (y i).pt ≤ 4
    rw [eq]
    exact d.cap _
  refine ⟨Label B,inferInstance,inferInstance,U,j,q,e.point ∘ f,?_,
    ⟨moved.to_fixed,h.lo,h.hi,h.nonneg,h.one,e.valid v,cap⟩,?_,?_,?_,?_⟩
  · rw [show Fintype.card (Label B) = (vertices B).card from Fintype.card_coe _]
    exact lt.trans_le (card_le_univ _)
  · intro i
    exact (moved.leaf_pos i).trans ((Carried.of_fixed d.toFixed).leaf_pos i).symm
  · have sets : anchors U j = (stamp b).image e.label := by
      rw [←home_eq,stamp,image_image]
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
