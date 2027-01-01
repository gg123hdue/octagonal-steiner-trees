import MarkedCarried

/-! Carrying a prescribed network through both kinds of diagonal change. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion
open Oct.Extremal (dev)
variable {V : Type} [DecidableEq V] {D B C : Complex V} {p : V → XY}
  {i j u v : V} {t : ℝ}

namespace Thread

theorem refl (g : Polygon D) (p : V → XY) : Thread D D p :=
  ⟨SameDisk.refl g (dev p),id,fun _ => rfl,fun _ => rfl,fun _ _ => le_rfl⟩

theorem trans (x : Thread D B p) (y : Thread B C p) : Thread D C p := by
  obtain ⟨f,a,b,c⟩ := x.push
  obtain ⟨g,d,e,h⟩ := y.push
  refine ⟨x.same.trans y.same,g ∘ f,?_,?_,fun _ _ => (h _ _).trans (c _ _)⟩
  · intro k
    rw [Function.comp_apply,a,d]
    rfl
  intro k
  rw [Function.comp_apply,e,b]

theorem swap {R P Q : Complex V} (g : Polygon D) (s : SameDisk D B (dev p))
    (w : Swap R P Q (dev p)) (old : R ∪ P = D) (new : R ∪ Q = B)
    (next : chordal Q (dev p) (Rounded.ofPlane 0)) : Thread D B p := by
  subst D B
  obtain ⟨r,h⟩ := w.toQ.replace w.cover.subset
  exact ⟨s,r,h.label s.boundary.same,h.dev,fun _ _ =>
    (h.short next ((g.joined (dev p) _ _).changeDev _)).2⟩

end Thread

theorem Cross.thread (q : Cross D (dev p) i j u v) : Thread D (revised D i j u v) p := by
  have sub : pairPatch i j u v ⊆ D := insert_subset q.second (singleton_subset_iff.mpr q.first)
  exact Thread.swap q.disk q.same q.swap (sdiff_union_of_subset sub)
    (by rw [Cross.new_patch];rfl) (q.convex.reverse.chord (rail_rounded 0))

theorem Hinge.thread {a : Finset V} (h : Hinge a {i,j} v) (g : Polygon D)
    (sub : flap a {i,j} v ⊆ D) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (onLine : dev p v = line (dev p i) (dev p j) t) :
    Thread D ((D \ flap a {i,j} v) ∪ splitAt {a} {i,j} v) p := by
  have vi : i ∈ ({i,j}:Finset V) := by simp
  have vj : j ∈ ({i,j}:Finset V) := by simp
  have ne : i≠j := by
    intro eq
    have q := h.two
    simp [eq] at q
  let w := blend (dirac i) (dirac j) t
  have st : Stellar {a} (dev p) {i,j} v w := by
    refine ⟨by simpa [vertices] using h.fresh,h.two.ge,⟨_,mem_singleton_self _,h.inc⟩,
      blend_simplex (dirac_mem vi) (dirac_mem vj) ⟨ht.1.le,ht.2.le⟩,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|e
      · simpa [w,blend,dirac,ne] using sub_pos.mpr ht.2
      · rw [mem_singleton.mp e]
        simpa [w,blend,dirac,Ne.symm ne] using ht.1
    · unfold w
      rw [evaluate_blend,vertex_eval (dev p) vi,vertex_eval (dev p) vj,onLine]
  exact Thread.swap g (h.flip g sub st) (h.swap g sub st)
    (sdiff_union_of_subset sub) rfl (st.chord (rail_rounded 0))

theorem Quad.thread (q : Quad D (dev p) i j u v t) : Thread D (revised D i j u v) p := by
  have h := q.hinge.thread q.disk q.sub q.between q.on_side
  rw [pair_eq,q.split] at h
  exact h

end Oct.Marked
