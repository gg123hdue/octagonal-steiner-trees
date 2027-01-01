import MarkedFan

/-!
Delete one abstract label from every face. A base edge already contained
in an outside arm may remain as a redundant face in the resulting complex.
Both possible representations cover one another, including at endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D L R : Complex V} {p : V → Plane} {q a b : V}

def trim (D : Complex V) (q : V) : Complex V := D.image fun t => t.erase q

theorem trim_vertices (D : Complex V) (q : V) :
    vertices (trim D q) = (vertices D).erase q := by
  ext i
  simp only [mem_vertices,trim,mem_image,mem_erase]
  grind

theorem trim_cover (D : Complex V) (q : V) : Covers D (trim D q) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  exact ⟨u,hu,erase_subset _ _⟩

theorem trim_edge (qa : q≠a) (qb : q≠b) : (tri q a b).erase q = {a,b} := by
  ext i
  simp only [tri,mem_erase,mem_insert,mem_singleton]
  grind

theorem trim_realize {x : V → ℝ} (h : x ∈ realization D) (z : x q=0) :
    x ∈ realization (trim D q) := by
  obtain ⟨t,ht,r⟩ := h
  refine ⟨_,mem_image_of_mem _ ht,simplex_restrict r (erase_subset _ _) ?_⟩
  intro i hi k
  have eq : i=q := by by_contra ne; exact k (mem_erase.mpr ⟨ne,hi⟩)
  exact eq.symm ▸ z

theorem trim_zero {x : V → ℝ} (h : x ∈ realization (trim D q)) : x q=0 := by
  obtain ⟨t,ht,k⟩ := h
  obtain ⟨u,_,rfl⟩ := mem_image.mp ht
  exact k.2.1 q (notMem_erase _ _)

theorem trim_mono (q : V) (sub : L ⊆ D) : trim L q ⊆ trim D q := image_subset_image sub

theorem Arm.both {e : Finset V} (h : Arm e R) :
    Covers (insert e R) (arm e R) ∧ Covers (arm e R) (insert e R) := by
  by_cases z : R = ∅
  · simp only [z,arm,ite_true]
    exact ⟨fun a ha => ⟨_,ha,Subset.refl _⟩,fun a ha => ⟨_,ha,Subset.refl _⟩⟩
  rw [arm,ite_eq_right z]
  refine ⟨fun t ht => ⟨_,mem_insert_of_mem ht,Subset.refl _⟩,?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|k
  · exact (h.resolve_left z).2
  · exact ⟨_,k,Subset.refl _⟩

theorem Fork.trim_eq (h : Fork D q a b L R) (qa : q≠a) (qb : q≠b) :
    trim D q = trim L q ∪ insert {a,b} R := by
  have no : q ∉ vertices R := by
    have z := h.swap.miss qb
    rw [h.right.support] at z
    exact fun e => z (mem_union_right _ e)
  have same : trim R q = R := by
    have eq : trim R q = R.image id := by
      apply image_congr
      intro t ht
      exact erase_eq_of_notMem (fun k => no (in_vertices ht k))
    exact eq.trans image_id
  unfold trim at same
  rw [h.cover,trim,image_insert,image_union,trim_edge qa qb,same]
  ext t
  simp only [trim,mem_union,mem_insert]
  grind

theorem Fork.trim_seam (h : Fork D q a b L R) (p : V → Plane) (qb : q≠b) (n : L≠∅) :
    Seam (trim L q) (insert {a,b} R) p b := by
  have right : vertices (insert {a,b} R) = vertices (arm {a,b} R) := by
    rw [vertices_add,h.right.support]
  have kl : b ∈ vertices (trim L q) := by
    obtain ⟨t,ht,k⟩ := (h.left.resolve_left n).2
    rw [trim_vertices]
    exact mem_erase.mpr ⟨qb.symm,in_vertices ht (k (by simp))⟩
  have kr : b ∈ vertices (insert {a,b} R) := by rw [right];exact h.right.edge (by simp)
  have joint : vertices (trim L q) ∩ vertices (insert {a,b} R) ⊆ ({b} : Finset V) := by
    rw [trim_vertices,right]
    refine Subset.trans ?_ (by exact le_of_eq h.joint)
    rw [h.left.support]
    exact inter_subset_inter (Subset.trans (erase_subset _ _) subset_union_right) (Subset.refl _)
  obtain ⟨x,hx,bx⟩ := mem_vertices.mp kl
  obtain ⟨y,hy,by'⟩ := mem_vertices.mp kr
  exact ⟨kl,kr,⟨x,hx,joint.trans (singleton_subset_iff.mpr bx)⟩,
    ⟨y,hy,joint.trans (singleton_subset_iff.mpr by')⟩,fun _ hi =>
      congrArg p (mem_singleton.mp (joint hi))⟩

end Oct.Marked
