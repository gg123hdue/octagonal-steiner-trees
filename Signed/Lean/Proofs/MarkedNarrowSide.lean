import MarkedNarrow
import MarkedFuseEarn

/-! A zero boundary side can be welded without sacrificing any
marked comparison, including the strictly convex one. For an internal
zero side the one-component lemma applies directly. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
  {D L R : Complex V} {p : V → XY} {i j v : V} {A : Tree M J} {s : ℝ} {l : M ⊕ J → ℝ}

theorem Weld.narrow (h : Weld D (dev p) i j v L R) (ok : Valid D (dev p))
    (many : 2 ≤ Fintype.card M) (tips : Tips A l) :
    Narrow A D p s l (vertices D).card := by
  intro a d
  obtain ⟨C,part,k,w⟩ := h.reduced ok
  have g := w.solid k part.solid
  let B := relabel D (fuse i j)
  let u := fuseLabel D i j
  have step {E : Type} [PseudoMetricSpace E] (r : Plane → E) (x y : Label D) :
      wire D (dev p) r x y ≤ wire B (dev p) r (u x) (u y) := by
    apply ((g (asPoint B (u x)) (asPoint B (u y))).changeDev (r ∘ develop B (dev p))).lower
    intro l c path
    obtain ⟨_,q⟩ := h.lift_route (f:=r) path (fuse_mark h.ne.1 x) (fuse_mark h.ne.1 y)
    exact q.bound
  choose r eq using fuse_onto D i j
  have down : Passage D B p a (u ∘ a) := by
    refine Passage.via (h.disk.solid _) r ?_ ?_ ?_
    · intro x y
      have t := step id (r x) (r y)
      simp only [u,eq] at t
      exact t
    · intro x y
      have t := step (Rounded.ofPlane 0) (r x) (r y)
      simp only [u,eq] at t
      exact t
    intro x
    refine le_antisymm ?_ ((h.disk.travel (dev p)).nn _ _)
    refine (step id _ _).trans ?_
    rw [Function.comp_apply,show u (r (u (a x))) = u (a x) from eq _]
    exact (g.travel.refl _).le
  obtain ⟨f,tree⟩ := d.witness
  have e : Earned A B (u ∘ a) p s l := down.earned (h.disk.solid _) g d
    ⟨_,tree.move (fusePoint D h.ne.1) (fun _ => fuse_mark h.ne.1 _)
      (fun _ => fuse_dev h.ne.1 h.zero _) (fun _ => h.test_contract _ _)⟩
  have n := part.narrow (s:=s) many tips ((card_le_card w.vert).trans_lt h.count)
  exact (Narrow.cover n part.solid w k _ e).back down

theorem Sides.narrow (h : Sides D {i,j} L R)
    (ok : Valid D (dev p)) (eq : dev p i = dev p j)
    (many : 2 ≤ Fintype.card M) (tips : Tips A l)
    : Narrow A D p s l (vertices D).card := by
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
  exact seam.sections many tips (.inl ⟨h.left,ok.restrict subset_union_left⟩)
    (.inl ⟨h.right,ok.restrict subset_union_right⟩) h.smaller.1 h.smaller.2

theorem narrow_zero (many : 2 ≤ Fintype.card M)
    (tips : Tips A l) (g : Polygon D) (ok : Valid D (dev p))
    (zero : ZeroSide D (dev p)) : Narrow A D p s l (vertices D).card := by
  obtain ⟨s,hs,i,hi,j,hj,ij,e⟩ := zero
  have sub : ({i,j} : Finset V) ⊆ s := insert_subset hi (singleton_subset_iff.mpr hj)
  have ct : ({i,j} : Finset V).card=2 := by simp [ij]
  by_cases rim : Rim D {i,j}
  · obtain ⟨v,_,triEq⟩ := exists_eq_insert_iff.mpr
      (show ({i,j}:Finset V) ⊆ s ∧ ({i,j}:Finset V).card+1=s.card from ⟨sub,by rw [ct,g.card s hs]⟩)
    rw [tri_ends] at triEq
    obtain ⟨L,R,fork⟩ := g.fork (i:=i) (j:=j) (v:=v) (triEq.symm ▸ hs) rim
    exact (Weld.mk g fork e).narrow ok many tips
  obtain ⟨L,R,w⟩ := g.sides hs ct sub rim
  exact w.narrow ok e many tips

end Oct.Marked
