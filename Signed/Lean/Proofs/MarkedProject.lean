import MarkedBill

/-! A projection with an unused complementary component fixes every
tree node in the zero-distance quotient. It can transport the whole
signed type and provides both label and bottleneck comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Smooth
variable {V M J : Type} [DecidableEq V] {A : Tree M J}
  {D C L R : Complex V} {p : V → XY} {z : V}
  {a : Option M → Label D} {b : Option M → Label C}
  {t : ℝ} {l : M ⊕ J → ℝ} {f : Tree.Node M J → Point D}

omit [DecidableEq V] in
theorem covers_sub (h : C ⊆ D) : Covers D C := fun x hx => ⟨x,h hx,Subset.rfl⟩

theorem Seam.residual (h : Seam L R (dev p) z) (g : Solid L (dev p)) (k : Solid R (dev p))
    (x : Point (L ∪ R)) :
    pathDist (L ∪ R) (dev p) x (includePoint subset_union_left (h.leftPoint x)) ≤
      pathDist R (dev p) (h.rightPoint x) (asPoint R h.rz) ∧
    pathDist (L ∪ R) (dev p) x (includePoint subset_union_right (h.rightPoint x)) ≤
      pathDist L (dev p) (h.leftPoint x) (asPoint L h.lz) := by
  by_cases hx : x.val ∈ realization L
  · rw [leftPoint,rightPoint,dite_eq_left hx,dite_eq_left hx]
    exact ⟨((h.solid g k).travel.refl x).trans_le (k.travel.nn _ _),
      ((covers_sub (subset_union_left : L ⊆ L ∪ R)).short (f:=id)
        (g ⟨x.val,hx⟩ (asPoint L h.lz))).2⟩
  · rw [leftPoint,rightPoint,dite_eq_right hx,dite_eq_right hx]
    have hy := (realize_union.mp x.property).resolve_left hx
    exact ⟨((covers_sub (subset_union_right : R ⊆ L ∪ R)).short (f:=id)
      (k ⟨x.val,hy⟩ (asPoint R h.rz))).2,
      ((h.solid g k).travel.refl x).trans_le (g.travel.nn _ _)⟩

variable [Fintype M] [Fintype J]
theorem Earned.project (d : Earned A D a p t l) (g : Solid D (dev p)) (k : Solid C (dev p))
    (u : Carried A D a p t l f) (sub : C ⊆ D)
    (r : Point D → Point C) (marks : ∀ i, r (asPoint D (a i)) = asPoint C (b i))
    (short : ∀ x y, gauge C p (r x) (r y) ≤ gauge D p x y)
    (zero : ∀ i, pathDist D (dev p) (f i) (includePoint sub (r (f i))) ≤ 0)
    (price : 1 ≤ alpha * plain C (stamp b) p) :
    Earned A C b p t l ∧ Tracks D C p a b := by
  have e (i) : pathDist D (dev p) (f i) (includePoint sub (r (f i))) = 0 :=
    le_antisymm (zero i) (g.travel.nn _ _)
  constructor
  · refine ⟨⟨_,u.move r marks ?_ (fun _ => short _ _)⟩,d.lo,d.hi,d.nonneg,d.one,price⟩
    intro i
    refine (same_development (x:=r (f i)) (y:=includePoint sub (r (f i))) (dev p) rfl).trans ?_
    exact (dist_eq_zero.mp (le_antisymm ((g _ _).chord.trans (zero i)) dist_nonneg)).symm
  · refine Tracks.back g (includeLabel sub)
      (fun i j => ((covers_sub sub).short (f:=id) (k (asPoint C i) (asPoint C j))).2) ?_
    intro i
    have h := e (leaf i)
    rw [u.mark,marks] at h
    exact h

theorem charge_zero (g : Solid D (dev p)) (A : Tree M J)
    (flat : (∑ e, pathDist D (dev p) (f (A.parent e)) (f (some e))) ≤ 0)
    (i j) : pathDist D (dev p) (f i) (f j) ≤ 0 := by
  rw [←A.net_weight] at flat
  exact (Linked.length_bound g.travel ((A.connected f i).symm.trans (A.connected f j))).trans flat

end Oct.Marked
