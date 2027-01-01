import MarkedDivide

/-! Passage from a subcomplex back to an actual polygon. A standalone
two-point segment cannot carry positive equality on three or more
terminal indices. Redundant faces change neither labels nor charges. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth Oct.Margin
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {D B C L R : Complex V} {p : V → XY} {z : V} {t : ℝ} {l : M ⊕ J → ℝ}
  {a : Option M → Label D} {b : Option M → Label B}

theorem price_pull (g : Solid D (dev p)) (k : Solid B (dev p))
    (r : Label B → Label D) (same : ∀ i, r (b i) = a i)
    (short : ∀ i j, labelDist D (dev p) (r i) (r j) ≤ labelDist B (dev p) i j) :
    plain D (stamp a) p ≤ plain B (stamp b) p := by
  have labels : (stamp b).image r = stamp a := by
    rw [stamp,stamp,image_image,show r ∘ b = a from funext same]
  rw [←labels]
  exact MST.price_map (k.wire_sym id) (g.wire_sym id) r short _

theorem Covers.earned (h : Covers D B) (g : Solid D (dev p)) (k : Solid B (dev p))
    (same : ∀ i, (a i).val = (b i).val)
    (d : Earned A D a p t l) (f : ∃ u, Carried A B b p t l u) : Earned A B b p t l :=
  ⟨f,d.lo,d.hi,d.nonneg,d.one,d.value.trans (mul_le_mul_of_nonneg_left
    (price_pull g k (fun x => ⟨x.val,h.vert x.property⟩) (fun i => Subtype.ext (same i).symm)
      (fun i j => (h.short (f:=id) (k (asPoint B i) (asPoint B j))).2)) alpha_pos.le)⟩

def Retain (A : Tree M J) (D : Complex V) (a : Option M → Label D) (p : V → XY)
    (t : ℝ) (l : M ⊕ J → ℝ) : Prop :=
  ∃ B, vertices B ⊆ vertices D ∧ Polygon B ∧ Valid B (dev p) ∧
    ∃ b, Earned A B b p t l ∧ Tracks D B p a b

theorem Retain.back (r : Retain A B b p t l)
    (sub : vertices B ⊆ vertices D) (tr : Tracks D B p a b) : Retain A D a p t l := by
  obtain ⟨C,h,g,v,c,d,w⟩ := r
  exact ⟨C,h.trans sub,g,v,c,d,tr.trans w⟩

def Ready (A : Tree M J) (D : Complex V) (p : V → XY) (t : ℝ) (l : M ⊕ J → ℝ) : Prop :=
  ∀ a, Earned A D a p t l → Retain A D a p t l

theorem Piece.ready (w : Piece D (dev p)) (many : 2 ≤ Fintype.card M)
    (gap : Gap (Fintype.card M)) : Ready A D p t l := by
  intro a d
  have bound : Reserve D p (Fintype.card (Option M)) :=
    w.reserve (by simpa using gap)
  have card := Fintype.card_le_of_injective a (d.injective bound)
  rcases w with ⟨g,v⟩ | ⟨e,he,rfl⟩
  · exact ⟨_,Subset.rfl,g,v,a,d,Tracks.refl _ _ _⟩
  · rw [Fintype.card_option,show Fintype.card (Label {e}) = 2 by
      simp [Label,vertices,he]] at card
    omega

theorem Ready.cover (h : Covers D B) (k : Covers B D)
    (g : Solid B (dev p)) (w : Ready A B p t l) : Ready A D p t l := by
  intro a d
  let b := fun i => (⟨(a i).val,k.vert (a i).property⟩ : Label B)
  have full := h.solid k g
  have f : ∃ u, Carried A B b p t l u := by
    obtain ⟨f,u⟩ := d.witness
    exact ⟨_,u.move k.up (fun _ => rfl) (fun _ => same_development _ rfl)
      (fun e => (k.short (f:=Rounded.ofPlane 0)
        ((full (f (A.parent e)) (f (some e))).changeDev _)).2)⟩
  exact (w b (h.earned full g (fun _ => rfl) d f)).back h.vert (Tracks.cover h g (fun _ => rfl))

theorem Seam.ready (h : Seam L R (dev p) z) (many : 2 ≤ Fintype.card M)
    (g : Reserve L p (Fintype.card (Option M))) (k : Reserve R p (Fintype.card (Option M)))
    (w : Ready A L p t l) (y : Ready A R p t l) : Ready A (L ∪ R) p t l := by
  intro a d
  rcases h.divide many g k d with ⟨d',u⟩ | ⟨d',u⟩
  · exact (w _ d').back (by rw [union_vertices]; exact subset_union_left) u
  · exact (y _ d').back (by rw [union_vertices]; exact subset_union_right) u

end Oct.Marked
