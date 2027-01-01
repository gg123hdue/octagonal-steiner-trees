import MarkedGermMap
import MarkedGermSwap

/-!
Induction principle for weak disks. A maximal flat-face flip preserves
the label count, and a zero seam or a flat boundary gives strictly
smaller pieces. A two-label piece is treated as a segment.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Lattice.Germ
open Finset Oct.Marked
open Oct.Motion (XY)
open Oct.Extremal (dev)

variable {V : Type} [DecidableEq V] {D L R : Complex V} {p : V → XY}
    {P : Complex V → Prop} {i j v : V}

private def Below (p : V → XY) (P : Complex V → Prop) (D : Complex V) : Prop :=
  ∀ C : Complex V, Piece C (dev p) → (vertices C).card < (vertices D).card → P C

private theorem weld (w : Stable p P) (h : Weld D (dev p) i j v L R)
    (ok : Valid D (dev p)) (ih : Below p P D) : P D := by
  obtain ⟨C,part,k,m⟩ := h.reduced ok
  obtain ⟨q⟩ := transit_weld h (m.solid k part.solid)
  obtain ⟨u⟩ := transit_cover k m part.solid
  exact w.change q (w.change u (ih _ part ((card_le_card m.vert).trans_lt h.count)))

private theorem sides (w : Stable p P) (h : Sides D {i,j} L R) (ok : Valid D (dev p))
    (eq : dev p i = dev p j) (ih : Below p P D) : P D := by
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
  exact w.seam seam (h.left.solid _) (h.right.solid _)
    (ih _ (.inl ⟨h.left,ok.restrict subset_union_left⟩) h.smaller.1)
    (ih _ (.inl ⟨h.right,ok.restrict subset_union_right⟩) h.smaller.2)

private theorem zero (w : Stable p P) (g : Polygon D) (ok : Valid D (dev p))
    (zero : ZeroSide D (dev p)) (ih : Below p P D) : P D := by
  obtain ⟨s,hs,i,hi,j,hj,ij,e⟩ := zero
  have sub : ({i,j} : Finset V) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have ct : ({i,j} : Finset V).card=2 := by simp [ij]
  by_cases rim : Oct.Marked.Rim D {i,j}
  · obtain ⟨v,_,triEq⟩ := exists_eq_insert_iff.mpr
      (show ({i,j}:Finset V) ⊆ s ∧ ({i,j}:Finset V).card+1=s.card from ⟨sub,by rw [ct,g.card s hs]⟩)
    rw [tri_ends] at triEq
    obtain ⟨L,R,fork⟩ := g.fork (i:=i) (j:=j) (v:=v) (triEq.symm ▸ hs) rim
    exact weld w (Weld.mk g fork e) ok ih
  obtain ⟨L,R,h⟩ := g.sides hs ct sub rim
  exact sides w h ok e ih

private theorem flat (w : Stable p P) (g : Polygon D) (ok : Valid D (dev p))
    (flat : FlatRim D (dev p)) (ih : Below p P D) : P D := by
  obtain ⟨i,j,v,h,r,u,hu,e⟩ := flat
  obtain ⟨L,R,cut⟩ := g.fork h r
  obtain ⟨ij,iv,jv⟩ := three_distinct (i:=i) (j:=j) (k:=v) (g.card _ h) rfl
  have bend : Bend (dev p) i j v u := ⟨ij,iv,jv,hu,e⟩
  have left := cut.left.piece (by simp [iv]) cut.sub.1 ok
  have right := cut.right.piece (by simp [jv]) cut.sub.2 ok
  have seam := cut.seam (dev p)
  have solid := seam.solid left.solid right.solid
  have alt := (Fork.cover_arms L R i j v).solid cut.arms_cover solid
  have eq : D = (L ∪ R) ∪ {tri i j v} := by rw [cut.cover];ext;simp
  subst D
  obtain ⟨x⟩ := transit_swap (cut.swap_bend bend) (g.solid _) alt
    (single_chord _ _ _) bend.test_chord (single_chord _ _ _) bend.chord
  obtain ⟨y⟩ := transit_cover cut.arms_cover (Fork.cover_arms L R i j v) solid
  exact w.change x (w.change y (w.seam seam left.solid right.solid
    (ih _ left (cut.shorter jv)) (ih _ right (cut.swap.shorter iv))))

/-- To treat every valid disk, it suffices to treat positive disks and
segments, and verify stability under zero seams and metric transfers. -/
theorem Stable.apply {D : Complex V} (w : Stable p P) (g : Polygon D) (h : Valid D (dev p)) : P D := by
  obtain ⟨B,run,ok,alt⟩ := flip_form g h
  have same := run.thread.same
  have ih : Below p P B := by
    intro C part lt
    rcases part with ⟨a,b⟩|⟨e,k,rfl⟩
    · exact Stable.apply w a b
    exact w.segment e k
  apply w.flips run
  rcases alt with pos|z|⟨_,f⟩
  · exact w.positive _ same.disk pos
  · exact zero w same.disk ok z ih
  exact flat w same.disk ok f ih
termination_by (vertices D).card
decreasing_by rw [same.boundary.same]; exact lt

end Oct.Lattice.Germ
