import MarkedOneSide

/-! Keep the strictly convex test distances as well as the octagonal
ones during all simplifications of a fixed signed tree. The threshold
n is the number of labels in the original mesh. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {D B L R : Complex V} {p : V → XY} {z : V} {A : Tree M J}
  {a : Option M → Label D} {b : Option M → Label B}
  {s : ℝ} {l : M ⊕ J → ℝ} {n : ℕ}

def SmallerType (A : Tree M J) (D : Complex V) (a : Option M → Label D)
    (p : V → XY) (s : ℝ) (l : M ⊕ J → ℝ) (n : ℕ) : Prop :=
  ∃ B, (vertices B).card < n ∧ Polygon B ∧ Valid B (dev p) ∧
    ∃ b, Earned A B b p s l ∧ Passage D B p a b

def Narrow (A : Tree M J) (D : Complex V) (p : V → XY) (s : ℝ) (l : M ⊕ J → ℝ) (n : ℕ) :=
  ∀ a, Earned A D a p s l → SmallerType A D a p s l n

theorem SmallerType.back (r : SmallerType A B b p s l n) (h : Passage D B p a b) :
    SmallerType A D a p s l n := by
  obtain ⟨C,lt,g,v,c,e,u⟩ := r
  exact ⟨C,lt,g,v,c,e,h.trans u⟩

theorem Piece.narrow (w : Piece D (dev p)) (many : 2 ≤ Fintype.card M)
    (tips : Tips A l) (lt : (vertices D).card < n) : Narrow A D p s l n := by
  intro a d
  have card := Fintype.card_le_of_injective a (d.distinct w.safe tips)
  rcases w with ⟨g,v⟩ | ⟨e,he,rfl⟩
  · exact ⟨_,lt,g,v,a,d,Passage.refl _ _ _⟩
  rw [Fintype.card_option,show Fintype.card (Label {e}) = 2 by
    simp [Label,vertices,he]] at card
  omega

theorem Narrow.cover (w : Narrow A B p s l n) (g : Solid B (dev p))
    (h : Covers D B) (k : Covers B D) : Narrow A D p s l n := by
  intro a d
  let b := fun i => (⟨(a i).val,k.vert (a i).property⟩ : Label B)
  have u : Passage D B p a b := Passage.cover h g (fun _ => rfl)
  have full := h.solid k g
  obtain ⟨f,t⟩ := d.witness
  have tree : Carried A B b p s l (k.up ∘ f) :=
    t.move k.up (fun _ => rfl) (fun _ => same_development _ rfl)
      (fun e => (k.short (f:=Rounded.ofPlane 0)
        ((full (f (A.parent e)) (f (some e))).changeDev _)).2)
  exact (w b (u.earned full g d ⟨_,tree⟩)).back u

theorem Seam.narrow (h : Seam L R (dev p) z) (many : 2 ≤ Fintype.card M)
    (tips : Tips A l) (g : Safe L p) (k : Safe R p)
    (w : Narrow A L p s l n) (t : Narrow A R p s l n) : Narrow A (L ∪ R) p s l n := by
  intro a d
  rcases h.choose many g k (h.safe g k) tips d with ⟨x,u⟩|⟨x,u⟩
  · exact (w _ x).back u
  · exact (t _ x).back u

theorem Seam.sections (h : Seam L R (dev p) z) (many : 2 ≤ Fintype.card M)
    (tips : Tips A l) (g : Piece L (dev p)) (k : Piece R (dev p))
    (lt : (vertices L).card < n) (rt : (vertices R).card < n) : Narrow A (L ∪ R) p s l n :=
  h.narrow many tips g.safe k.safe (g.narrow many tips lt) (k.narrow many tips rt)

end Oct.Marked
