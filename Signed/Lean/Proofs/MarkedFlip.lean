import MarkedHinge

/-!
Metric-preserving diagonal flip. The point v is strictly between the
endpoints of s. The vertex on the other side can be anywhere, even
collinear with the old diagonal or coincident with v. No area test,
longest-edge test, or comparison-norm constant is used here.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D D' D'' : Complex V} {p : V → Plane}
  {a s : Finset V} {v : V} {w : V → ℝ}

structure SameDisk (D D' : Complex V) (p : V → Plane) : Prop where
  disk : Polygon D'
  boundary : KeepsBoundary D D'
  metric : ∀ {E : Type} [PseudoMetricSpace E] {f : Plane → E}, Rail f →
    ∀ i j : Label D,
    wire D' p f (rename boundary.same i) (rename boundary.same j) = wire D p f i j
  comparison : ∀ {E : Type} [PseudoMetricSpace E] {f : Plane → E}, Rail f →
    ∀ A : Finset (Label D),
    MST.price (wire D' p f) (A.image (rename boundary.same)) = MST.price (wire D p f) A
  steiner : ∀ A : Finset (Label D),
    markedS D' p (A.image (rename boundary.same)) = markedS D p A

theorem SameDisk.refl (g : Polygon D) (p : V → Plane) : SameDisk D D p := by
  refine ⟨g,⟨rfl,fun _ _ h => h⟩,fun _ _ _ => rfl,?_,?_⟩
  · intro E _ f _ A
    rw [show rename (D:=D) (D':=D) rfl = id by rfl,image_id]
  · intro A
    rw [show rename (D:=D) (D':=D) rfl = id by rfl,image_id]

theorem SameDisk.trans (g : SameDisk D D' p) (h : SameDisk D' D'' p) :
    SameDisk D D'' p := by
  let k : KeepsBoundary D D'' := ⟨g.boundary.same.trans h.boundary.same,
    fun e he b => h.boundary.keep _ he (g.boundary.keep _ he b)⟩
  have maps : rename k.same = (rename h.boundary.same) ∘ (rename g.boundary.same) := rfl
  refine ⟨h.disk,k,?_,?_,?_⟩
  · intro E _ f rail i j
    rw [maps,Function.comp_apply,Function.comp_apply,h.metric rail,g.metric rail]
  · intro E _ f rail A
    rw [maps,← image_image,h.comparison rail,g.comparison rail]
  · intro A
    rw [maps,← image_image,h.steiner,g.steiner]

theorem Hinge.swap (h : Hinge a s v) (g : Polygon D) (sub : flap a s v ⊆ D)
    (st : Stellar {a} p s v w) :
    Swap (D \ flap a s v) (flap a s v) (splitAt {a} s v) p := by
  refine ⟨st.patch_vertices,st.patch_region,?_,?_⟩
  · intro b hb t ht
    obtain ⟨i,hi,ib⟩ := not_subset.mp (h.context g sub hb).1
    refine ⟨_,split_makes (mem_singleton_self a) h.inc hi,?_⟩
    intro j hj
    have ha : j ∈ insert v a := h.support ▸ in_vertices ht (mem_inter.mp hj).2
    apply mem_insert.mpr
    exact (mem_insert.mp ha).imp_right fun k =>
      mem_erase.mpr ⟨fun e => ib (e ▸ (mem_inter.mp hj).1),k⟩
  · intro b hb t ht
    have ha : b ∩ t ⊆ insert v a := by
      rw [← h.support,h.keeps.same]
      exact inter_subset_right.trans (in_vertices ht)
    by_cases hv : v ∈ b
    · refine ⟨_,mem_lip,?_⟩
      intro j hj
      apply mem_insert.mpr
      exact (mem_insert.mp (ha hj)).imp_right ((h.context g sub hb).2 hv _ (mem_inter.mp hj).1)
    · refine ⟨_,mem_base,?_⟩
      intro j hj
      exact (mem_insert.mp (ha hj)).resolve_left (fun e => hv (e ▸ (mem_inter.mp hj).1))

theorem Hinge.flip (h : Hinge a s v) (g : Polygon D) (sub : flap a s v ⊆ D)
    (st : Stellar {a} p s v w) : SameDisk D ((D \ flap a s v) ∪ splitAt {a} s v) p := by
  let R := D \ flap a s v
  have eq : R ∪ flap a s v = D := sdiff_union_of_subset sub
  have d : Polygon (R ∪ flap a s v) := eq.symm ▸ g
  obtain ⟨d',k⟩ := h.change g sub
  have pres : KeepsBoundary (R ∪ flap a s v) (R ∪ splitAt {a} s v) := by rw [eq];exact k
  have q := h.swap g sub st
  have goal : SameDisk (R ∪ flap a s v) (R ∪ splitAt {a} s v) p := by
    refine ⟨d',pres,?_,?_,?_⟩
    · intro E _ f rail
      exact q.wires d d' (st.flap_chord f) (st.chord rail)
    · intro E _ f rail
      exact q.price d d' (st.flap_chord f) (st.chord rail)
    · exact q.steiner d d' (st.flap_chord id) (st.chord rail_id)
  rw [eq] at goal
  exact goal

/-- Direct version for a point on the interior of the diagonal, specified
by the ordinary affine segment formula. -/
theorem Hinge.flip_line {i j : V} (h : Hinge a {i,j} v) (g : Polygon D)
    (sub : flap a {i,j} v ⊆ D) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (onLine : p v = line (p i) (p j) t) :
    SameDisk D ((D \ flap a {i,j} v) ∪ splitAt {a} {i,j} v) p := by
  have vi : i ∈ ({i,j}:Finset V) := by simp
  have vj : j ∈ ({i,j}:Finset V) := by simp
  have ne : i≠j := by
    intro eq
    have q := h.two
    simp [eq] at q
  let w := blend (dirac i) (dirac j) t
  have st : Stellar {a} p {i,j} v w := by
    refine ⟨by simpa [vertices] using h.fresh,h.two.ge,⟨_,mem_singleton_self _,h.inc⟩,
      blend_simplex (dirac_mem vi) (dirac_mem vj) ⟨ht.1.le,ht.2.le⟩,?_,?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|e
      · simpa [w,blend,dirac,ne] using sub_pos.mpr ht.2
      · rw [mem_singleton.mp e]
        simpa [w,blend,dirac,Ne.symm ne] using ht.1
    · unfold w
      rw [evaluate_blend,vertex_eval p vi,vertex_eval p vj,onLine]
  exact h.flip g sub st

end Oct.Marked
