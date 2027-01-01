import MarkedExtract
import MarkedExtend
import MarkedTrimCases

/-!
A nonexpanding retraction reduces a strict violation if all marked
labels survive. No choice of a nearest retained label is made for
an unmarked vertex. In particular the removed vertex may project to
the interior of a segment.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {E : Type} [PseudoMetricSpace E]
  {D C : Complex V} {p : V → Plane} {q : V} {f : Plane → E} {α : ℝ} {m : ℕ}
  {A : Finset (Label D)}

theorem Retracts.violation {r} (h : Retracts D C p r) (inc : Covers D C)
    (g : Solid D p) (k : Solid C p) (nn : 0 ≤ α)
    (survive : ∀ i ∈ A, i.val ∈ vertices C) (count : A.card ≤ m)
    (bad : markedS D p A < α * MST.price (wire D p f) A) : Violation C p f α m := by
  let down := fun i : ↥A => (⟨i.val.val,survive _ i.property⟩ : Label C)
  let up := fun j : Label C => (⟨j.val,inc.vert j.property⟩ : Label D)
  let B := A.attach.image down
  have sz : B.card ≤ m :=
    card_image_le.trans (card_attach.le.trans count)
  have same : B.image up = A := by
    unfold B
    rw [image_image]
    ext i
    constructor
    · intro e
      obtain ⟨j,_,rfl⟩ := mem_image.mp e
      exact j.property
    · intro hi
      exact mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩
  have ineq : MST.price (wire D p f) A ≤ MST.price (wire C p f) B := by
    rw [← same]
    apply MST.price_map (k.wire_sym f) (g.wire_sym f)
    intro i j
    exact (inc.short ((k (asPoint C i) (asPoint C j)).changeDev (f ∘ develop C p))).2
  obtain ⟨K,n,c⟩ := g.minimum A
  have net := n.image r
  have fixes : (r ∘ asPoint D) ∘ up = asPoint C := by
    funext i
    exact Subtype.ext (h.fixes (asPoint D (up i)) (asPoint C i).property)
  rw [← same,image_image,image_image,fixes] at net
  refine ⟨B,sz,lt_of_le_of_lt ((steiner_le k.travel net).trans ?_)
    (lt_of_lt_of_le bad (mul_le_mul_of_nonneg_left ineq nn))⟩
  rw [← c]
  exact weight_mono _ _ fun _ _ => (h.short _ _).2

theorem fan_smaller (g : Polygon D) (pos : Positive D p) (hq : q ∈ vertices D)
    (sector : Sector (vertices D) p q) (free : ∀ i ∈ A, i.val ≠ q)
    (rail : Rail f) (nn : 0 ≤ α) (count : A.card ≤ m)
    (bad : markedS D p A < α * MST.price (wire D p f) A) : Smaller D p f α m := by
  obtain ⟨B,same,ok,straight⟩ := straighten g pos sector
  rw [same.boundary.same] at hq sector
  obtain ⟨a,b,r,rim⟩ := sector.start same.disk ok hq
  obtain ⟨z,d,chain⟩ := fan_of_rim B same.disk ok r rim straight
  obtain ⟨_,localMap⟩ := chain.retract
  have gd := same.disk.solid p
  obtain ⟨_,h⟩ := localMap.extend_fan gd
  obtain ⟨gc,reduce⟩ := trim_cases (f:=f) (m:=m) B same.disk ok r rim nn
  let M := A.image (rename same.boundary.same)
  have survive : ∀ i ∈ M, i.val ∈ vertices (trim B q) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [trim_vertices]
    exact mem_erase.mpr ⟨free _ hj,(rename same.boundary.same j).property⟩
  refine Smaller.same ?_ same.boundary.same
  apply reduce
  apply h.violation (trim_cover B q) gd gc nn survive (card_image_le.trans count)
  unfold M
  rw [same.steiner,same.comparison rail]
  exact bad

theorem sector_marked (g : Polygon D) (pos : Positive D p) (hq : q ∈ vertices D)
    (sector : Sector (vertices D) p q) (rail : Rail f) (nn : 0 ≤ α) (count : A.card ≤ m)
    (bad : markedS D p A < α * MST.price (wire D p f) A) (min : ¬ Smaller D p f α m) :
    ∃ i ∈ A, i.val = q := by
  by_contra! free
  exact min (fan_smaller g pos hq sector free rail nn count bad)

end Oct.Marked
