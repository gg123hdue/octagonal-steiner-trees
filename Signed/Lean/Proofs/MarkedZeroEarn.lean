import MarkedFuseEarn

/-! A degenerate side cannot occur at a least-cardinality fixed
equality type. A boundary side is welded, an internal side is cut. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Margin
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {A : Tree M J} {p : V → XY} {i j v : V} {t : ℝ} {l : M ⊕ J → ℝ}
  {D L R : Complex V} {a : Option M → Label D}

theorem Seam.reduce (h : Seam L R (dev p) v)
    (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M))
    (x : Piece L (dev p)) (y : Piece R (dev p))
    (lt : (vertices L).card < (vertices (L ∪ R)).card)
    (rt : (vertices R).card < (vertices (L ∪ R)).card)
    {b : Option M → Label (L ∪ R)} (d : Earned A (L ∪ R) b p t l) :
    Reduced A (L ∪ R) b p t l := by
  have gap' : Gap (Fintype.card (Option M)-1) := by simpa using gap
  rcases h.divide many (x.reserve gap') (y.reserve gap') d with ⟨d',u⟩ | ⟨d',u⟩
  · exact (x.ready many gap _ d').reduce lt u
  · exact (y.ready many gap _ d').reduce rt u

theorem Sides.equal_reduce (h : Sides D {i,j} L R)
    (ok : Valid D (dev p)) (eq : dev p i = dev p j)
    (many : 2 ≤ Fintype.card M) (gap : Gap (Fintype.card M))
    (d : Earned A D a p t l) : Reduced A D a p t l := by
  have joint := h.joint
  have both : i ∈ vertices L ∩ vertices R := by rw [joint];simp
  have seam : Seam L R (dev p) i := by
    refine ⟨(mem_inter.mp both).1,(mem_inter.mp both).2,?_,?_,?_⟩
    · rw [joint];exact h.first
    · rw [joint];exact h.last
    · rw [joint]
      intro v hv
      rcases mem_insert.mp hv with rfl|e
      · rfl
      · rw [mem_singleton.mp e,eq]
  have e := h.cover
  subst D
  exact seam.reduce many gap (.inl ⟨h.left,ok.restrict subset_union_left⟩)
    (.inl ⟨h.right,ok.restrict subset_union_right⟩) h.smaller.1 h.smaller.2 d

theorem Earned.zero (d : Earned A D a p t l) (many : 2 ≤ Fintype.card M)
    (gap : Gap (Fintype.card M)) (g : Polygon D) (ok : Valid D (dev p))
    (zero : ZeroSide D (dev p)) : Reduced A D a p t l := by
  obtain ⟨s,hs,i,hi,j,hj,ij,e⟩ := zero
  have sub : ({i,j} : Finset V) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have ct : ({i,j} : Finset V).card=2 := by simp [ij]
  by_cases rim : Rim D {i,j}
  · obtain ⟨v,_,triEq⟩ := exists_eq_insert_iff.mpr
      (show ({i,j}:Finset V) ⊆ s ∧ ({i,j}:Finset V).card+1=s.card from ⟨sub,by rw [ct,g.card s hs]⟩)
    rw [tri_ends] at triEq
    obtain ⟨L,R,fork⟩ := g.fork (i:=i) (j:=j) (v:=v) (triEq.symm ▸ hs) rim
    exact (Weld.mk g fork e).equal_contract ok many gap d
  obtain ⟨L,R,w⟩ := g.sides hs ct sub rim
  exact w.equal_reduce ok e many gap d

end Oct.Marked
