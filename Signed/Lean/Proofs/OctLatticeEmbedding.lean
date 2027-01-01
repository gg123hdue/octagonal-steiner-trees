import OctLatticeBarycentric

/-!
The convex comparison placement has no crossings, including on shared seams.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset

namespace Wind
variable {V : Type} [DecidableEq V] {D : Complex V} {n : V → ℕ}
    {p : V → Plane} {a b : Finset V} {i j v : V} {w z : V → ℝ}

def Embedded (D : Complex V) (n : V → ℕ) :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ w ∈ simplex a, ∀ z ∈ simplex b,
    project n a w = project n b z → w = z

theorem support (rim : Flux.ConvexRim D p n) (edge : Exposed D p i j)
    (hb : b ∈ D) (hz : z ∈ simplex b) :
    0 ≤ det (side n i j) (project n b z - mark (n i)) := by
  rw [project_det _ _ _ hz]
  refine sum_nonneg (fun k hk => mul_nonneg (hz.1 k) ?_)
  rcases rim edge k (in_vertices hb hk) with rfl|rfl|g
  · simp [det]
  · have e : det (side n i j) (side n i j) = 0 := by unfold det;ring
    exact e.ge
  exact (ccw_of_around g).le

theorem clip (rim : Flux.ConvexRim D p n) (edge : Exposed D p i j)
    (order : Around (n i) (n v) (n j))
    (hw : w ∈ simplex {v,i,j}) (hb : b ∈ D) (hz : z ∈ simplex b)
    (eq : project n {v,i,j} w = project n b z) :
    w ∈ simplex {i,j} := by
  have h := support rim edge hb hz
  rw [← eq,corner_height hw] at h
  have neg : det (side n i j) (side n i v) < 0 := by
    rw [det_rev]
    exact neg_neg_of_pos (ccw_of_around order)
  have zero : w v = 0 := le_antisymm (le_of_not_gt (fun a => (mul_neg_of_pos_of_neg a neg).not_ge h)) (hw.1 _)
  refine ⟨hw.1,?_,?_⟩
  · intro k hk
    by_cases e : k = v
    · exact e.symm ▸ zero
    exact hw.2.1 k (by simp [e,hk])
  have ne : v ∉ ({i,j} : Finset V) := by
    have vi : v ≠ i := by intro e; rw [e] at order; unfold Around at order; omega
    have vj : v ≠ j := by intro e; rw [e] at order; unfold Around at order; omega
    simp [vi,vj]
  have hsum := hw.2.2
  rwa [sum_insert ne,zero,zero_add] at hsum

theorem insert_embedded (reg : Regular (insert {v,i,j} D) p)
    (fresh : v ∉ vertices D) (edge : Exposed D p i j)
    (dst : Flux.Distinct (insert {v,i,j} D) n)
    (o : Flux.Ordered (insert {v,i,j} D) p n)
    (old : Embedded D n) (rim : Flux.ConvexRim D p n) :
    Embedded (insert {v,i,j} D) n := by
  have order := o (Flux.first_triangle reg fresh edge).rotate.rotate
  obtain ⟨a,ha⟩ := edge.1
  have mixed {w z : V → ℝ} {b : Finset V} (hw : w ∈ simplex {v,i,j})
      (hb : b ∈ D) (hz : z ∈ simplex b) (e : project n {v,i,j} w = project n b z) :
      w = z := by
    have h := clip rim edge order hw hb hz e
    have left : ({i,j} : Finset V) ⊆ {i,j,a} := by intro k; simp;tauto
    have right : ({i,j} : Finset V) ⊆ {v,i,j} := subset_insert _ _
    apply old _ ha.1 _ hb w (simplex_subset left h) z hz
    rw [← project_subset _ left h, project_subset _ right h,e]
  intro b hb c hc w hw z hz h
  rcases mem_insert.mp hb with rfl|hb <;> rcases mem_insert.mp hc with rfl|hc
  · have m := mem_insert_self ({v,i,j} : Finset V) D
    exact injective_face (reg.size _ m)
      (fun x hx y hy => dst x (in_vertices m hx) y (in_vertices m hy)) hw hz h
  · exact mixed hw hc hz h
  · exact (mixed hz hb hw h.symm).symm
  exact old b hb c hc w hw z hz h

theorem embed (d : Polygon D) (reg : Regular D p)
    (dst : Flux.Distinct D n) (o : Flux.Ordered D p n) : Embedded D n := by
  induction d with
  | @start a h =>
    intro b hb c hc w hw z hz eq
    have m := in_vertices (mem_singleton_self a)
    rw [mem_singleton.mp hb] at hw eq
    rw [mem_singleton.mp hc] at hz eq
    exact injective_face h (fun x hx y hy => dst x (m hx) y (m hy)) hw hz eq
  | @ear B a e v d ha he sub edge fresh ih =>
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    have old := reg.sub (subset_insert _ _ : B ⊆ insert {v,i,j} B)
    have lift (k : V) (hk : k ∈ vertices B) : k ∈ vertices (insert {v,i,j} B) := by
      obtain ⟨f,hf,g⟩ := mem_vertices.mp hk
      exact mem_vertices.mpr ⟨f,mem_insert_of_mem hf,g⟩
    have d' : Flux.Distinct B n := fun x hx y hy => dst x (lift _ hx) y (lift _ hy)
    have o' : Flux.Ordered B p n := fun _ _ _ h => o (h.extend (subset_insert _ _))
    have prev := ih old d' o'
    have rim := Flux.convex d old d' o'
    rcases old.select hij ⟨a,ha,sub,edge⟩ with h|h
    · exact insert_embedded reg fresh h dst o prev rim
    rw [Finset.pair_comm i j] at reg dst o ⊢
    exact insert_embedded reg fresh h dst o prev rim

theorem compare_injective (L : Listing D) (d : Polygon D)
    (reg : Regular D p) (o : L.Forward p) : Function.Injective (compare L) := by
  have dst : Flux.Distinct D L.index := by
    intro i hi j hj eq
    rw [← L.atVertex _ hi,eq,L.atVertex _ hj]
  have all := embed d reg dst (fun _ _ _ h => Flux.ccw L d reg o h)
  intro x y he
  obtain ⟨a,ha,hx⟩ := x.property
  obtain ⟨b,hb,hy⟩ := y.property
  refine Subtype.ext (all _ ha _ hb x.val hx y.val hy ?_)
  rw [project_subset L.index (in_vertices ha) hx,project_subset L.index (in_vertices hb) hy]
  exact he

theorem compare_high (L : Listing D) (i : Label D) (x : Point D)
    (hn : x ≠ asPoint D i) : high (L.index i.val) (compare L x) := by
  have cover : ∃ j ∈ vertices D, j ≠ i.val ∧ 0 < x.val j := by
    by_contra! g
    have u (j : V) (hj : j ≠ i.val) : x.val j = 0 := by
      by_cases m : j ∈ vertices D
      · exact le_antisymm (g j m hj) ((simplex_point x).1 j)
      exact (simplex_point x).2.1 _ m
    apply hn
    apply Subtype.ext
    funext j
    change x.val j = dirac i.val j
    by_cases e : j = i.val
    · subst j
      have s := (simplex_point x).2.2
      rw [sum_eq_single_of_mem i.val i.property (fun j _ ne => u j ne)] at s
      simp [dirac,s]
    simp [dirac,e,u j e]
  obtain ⟨j,hj,ne,h⟩ := cover
  have others (k : V) (hk : k ∈ vertices D) (ne : k ≠ i.val) :
      high (L.index i.val) (mark (L.index k)) := by
    apply above
    intro eq
    apply ne
    rw [← L.atVertex _ hk,← eq,L.atVertex _ i.property]
  rw [high,compare,project_det _ _ _ (simplex_point x)]
  refine sum_pos' (fun k hk => mul_nonneg ((simplex_point x).1 k) ?_)
    ⟨j,hj,mul_pos h (others j hj ne)⟩
  by_cases e : k = i.val
  · simp [e,det]
  exact (others k hk e).le

end Wind

end
end Oct.Lattice
