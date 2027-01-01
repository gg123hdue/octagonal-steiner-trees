import MarkedSides
import MarkedViolation

/-!
An internal zero side separates the violation into two smaller polygons.
Both endpoint names are retained on both sides. Projecting the marks as
sets prevents an increase of the mark count, even with repeated positions.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V E : Type*} [DecidableEq V] [PseudoMetricSpace E]
  {L R D B : Complex V} {p : V → Plane} {f : Plane → E} {i j : V}
  {α : ℝ} {m : ℕ}

def Piece (D : Complex V) (p : V → Plane) : Prop :=
  (Polygon D ∧ Valid D p) ∨ ∃ a : Finset V, a.card=2 ∧ D={a}

theorem Piece.solid (h : Piece D p) : Solid D p := by
  rcases h with ⟨g,_⟩|⟨a,_,rfl⟩
  · exact g.solid p
  · exact singleton_solid _ _

def Smaller (D : Complex V) (p : V → Plane) (f : Plane → E) (α : ℝ) (m : ℕ) :=
  ∃ B, Piece B p ∧ (vertices B).card < (vertices D).card ∧ Violation B p f α m

theorem Sides.smaller_zero (h : Sides D {i,j} L R)
    (ok : Valid D p) (eq : p i=p j) (nn : 0 ≤ α)
    (bad : Violation D p f α m) : Smaller D p f α m := by
  have joint := h.joint
  have inBoth : i ∈ vertices L ∩ vertices R := by rw [joint];simp
  have seam : Seam L R p i := by
    refine ⟨(mem_inter.mp inBoth).1,(mem_inter.mp inBoth).2,?_,?_,?_⟩
    · rw [joint];exact h.first
    · rw [joint];exact h.last
    · rw [joint]
      intro v hv
      rcases mem_insert.mp hv with rfl|e
      · rfl
      · rw [mem_singleton.mp e,eq]
  have l : L ⊆ D := by rw [h.cover];exact subset_union_left
  have r : R ⊆ D := by rw [h.cover];exact subset_union_right
  rw [h.cover] at bad
  rcases seam.violation (h.left.solid _) (h.right.solid _) nn bad with a|b
  · exact ⟨L,Or.inl ⟨h.left,ok.restrict l⟩,h.smaller.1,a⟩
  · exact ⟨R,Or.inl ⟨h.right,ok.restrict r⟩,h.smaller.2,b⟩

def ZeroRim (D : Complex V) (p : V → Plane) : Prop :=
  ∃ i j v, tri i j v ∈ D ∧ Rim D {i,j} ∧ p i=p j

theorem zero_internal (g : Polygon D) (ok : Valid D p) (nn : 0 ≤ α)
    (bad : Violation D p f α m) (zero : ZeroSide D p) :
    ZeroRim D p ∨ Smaller D p f α m := by
  obtain ⟨a,ha,i,hi,j,hj,ij,e⟩ := zero
  have sub : ({i,j} : Finset V) ⊆ a := insert_subset hi (singleton_subset_iff.mpr hj)
  have ct : ({i,j} : Finset V).card=2 := by simp [ij]
  by_cases rim : Rim D {i,j}
  · obtain ⟨v,_,triEq⟩ := exists_eq_insert_iff.mpr
      (show ({i,j}:Finset V) ⊆ a ∧ ({i,j}:Finset V).card+1=a.card from ⟨sub,by rw [ct,g.card a ha]⟩)
    rw [tri_ends] at triEq
    exact Or.inl ⟨i,j,v,triEq.symm ▸ ha,rim,e⟩
  · obtain ⟨L,R,w⟩ := g.sides ha ct sub rim
    exact Or.inr (w.smaller_zero ok e nn bad)

end Oct.Marked
