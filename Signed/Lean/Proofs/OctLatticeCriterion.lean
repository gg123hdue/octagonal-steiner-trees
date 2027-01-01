import OctLatticeLayout
import OctLatticeIrreducible
import OctFirstSix

/-!
Reduction to the strict-split marked disk case, retaining the original terminal positions.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

def Single (s : Finset Plane) := ∃ b : Block, b.sites = s

/-- The remaining purely planar irreducible assertion. -/
def Atomic := ∀ s : Finset Plane, 2 ≤ s.card → Exact s → Uncut s → Single s

/-- A stronger disk-only input. Neither the cardinality nor the developed
injectivity of the marks is included in its hypotheses beyond the three-mark
minimum. Only original developments are used, with no relabelling or
re-embedding on the way to the planar conclusion. -/
def DiskModel :=
  ∀ {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane} {M : Finset (Label D)},
    Polygon D → Positive D p → 3 ≤ M.card →
    Extremal.Clear D M (fun i => (p i).pt) →
    markedS D p M = alpha * MST.price (labelDist D p) M →
    Single (M.image (fun j => p j.val))

variable {s : Finset Plane} {V : Type} [DecidableEq V] {D : Complex V}
  {p : V → Plane} {m : ↥s → Label D}

theorem Profile.names (h : Profile s D p m) :
    (univ.image m).image (fun j => p j.val) = s := by
  rw [image_image]
  simp only [Function.comp_def,h.places]
  exact original_sites s

theorem Profile.count (h : Profile s D p m) : (univ.image m).card = s.card := by
  rw [card_image_of_injective _ h.marks,card_univ,Fintype.card_coe]

theorem Exact.many (e : Exact s) (two : 2 ≤ s.card) : 6 ≤ s.card := by
  refine Margin.first_six.2 ⟨s,two,rfl,?_⟩
  exact (div_eq_iff ((terminal_positive _).mpr two).ne').mpr e

theorem DiskModel.atomic (rigid : DiskModel) : Atomic := by
  intro t two e uncut
  have many := e.many two
  obtain ⟨D,p,m,h⟩ := uncut.lift e (by omega)
  rw [← h.names]
  exact rigid h.polygon h.positive (by rw [h.count];omega)
    (h.clear e uncut (card_pos.mp (by omega))) (h.equality e)

theorem Single.built (h : Single s) : Built s := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨_,_,.one b⟩

theorem Atomic.build {s : Finset Plane} (atom : Atomic) (two : 2 ≤ s.card) (e : Exact s) : Built s := by
  by_cases u : Uncut s
  · exact (atom s two e u).built
  obtain ⟨l,r,v,d,c,x,y⟩ := decomposition e u
  exact (Atomic.build atom d.left x).join (Atomic.build atom d.right y) d c
termination_by s.card
decreasing_by
  · exact d.smaller.1
  · exact d.smaller.2

theorem Atomic.characterization (atom : Atomic) (two : 2 ≤ s.card) :
    Exact s ↔ Built s := ⟨atom.build two,Built.sufficient⟩

theorem DiskModel.characterization (rigid : DiskModel) (two : 2 ≤ s.card) :
    Exact s ↔ Built s := rigid.atomic.characterization two

theorem Built.count (h : Built s) : ∃ n : ℕ, 0 < n ∧ s.card = 5 * n + 1 := by
  obtain ⟨_,P,t⟩ := h
  exact ⟨P.length,t.size⟩

end Assembly

end
end Oct.Lattice
