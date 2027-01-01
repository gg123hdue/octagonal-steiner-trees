import MarkedPolygon
import MotionLevels

/-! Exposed sides and incidences under the gluing of one ear. -/

set_option autoImplicit false
namespace Oct.Motion.Number
open Oct.Marked

variable {V : Type} [DecidableEq V] {D : Complex V}
  {i j v x y : V}

def Edge (D : Complex V) (i j : V) : Prop := ∃ f ∈ D, i ∈ f ∧ j ∈ f

def Side (D : Complex V) (i j : V) : Prop :=
  ∃ f ∈ D, i ∈ f ∧ j ∈ f ∧ ∀ g ∈ D, i ∈ g → j ∈ g → g = f

theorem edge_vertices (h : Edge D i j) : i ∈ vertices D ∧ j ∈ vertices D := by
  obtain ⟨f,hf,a,b⟩ := h
  exact ⟨mem_vertices.mpr ⟨f,hf,a⟩,mem_vertices.mpr ⟨f,hf,b⟩⟩

omit [DecidableEq V] in
theorem edge_swap (h : Edge D i j) : Edge D j i := by
  obtain ⟨f,hf,a,b⟩ := h
  exact ⟨f,hf,b,a⟩

omit [DecidableEq V] in
theorem side_swap (h : Side D i j) : Side D j i := by
  obtain ⟨f,hf,a,b,e⟩ := h
  exact ⟨f,hf,b,a,fun g hg u v => e g hg v u⟩

theorem side_vertices (h : Side D i j) : i ∈ vertices D ∧ j ∈ vertices D := by
  obtain ⟨f,hf,a,b,_⟩ := h
  exact edge_vertices ⟨f,hf,a,b⟩

abbrev glued (D : Complex V) (i j v : V) : Complex V := insert {v,i,j} D

theorem membership (s : Side D i j) (v : V) :
    vertices (glued D i j v) = insert v (vertices D) := by
  obtain ⟨hi,hj⟩ := side_vertices s
  ext x
  simp only [glued,mem_vertices,Finset.mem_insert]
  simp only [mem_vertices] at hi hj
  grind

theorem old_ne (hv : v ∉ vertices D) (hx : x ∈ vertices D) : x ≠ v :=
  fun he => hv (he ▸ hx)

theorem edge_old (s : Side D i j) (hv : v ∉ vertices D)
    (hx : x ∈ vertices D) (hy : y ∈ vertices D)
    (h : Edge (glued D i j v) x y) : Edge D x y := by
  obtain ⟨f,hf,a,b⟩ := h
  rcases Finset.mem_insert.mp hf with h|h
  · subst f
    have ex := old_ne hv hx
    have ey := old_ne hv hy
    obtain ⟨g,hg,gi,gj,_⟩ := s
    refine ⟨g,hg,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at a b
    grind
  · exact ⟨f,h,a,b⟩

theorem new_end (hv : v ∉ vertices D) (h : Edge (glued D i j v) v x)
    (hx : x ≠ v) : x=i ∨ x=j := by
  obtain ⟨f,hf,a,b⟩ := h
  rcases Finset.mem_insert.mp hf with h|h
  · subst f
    simpa [hx] using b
  · exact (hv (mem_vertices.mpr ⟨f,h,a⟩)).elim

theorem new_side (hv : v ∉ vertices D) (hx : x ≠ v) :
    Side (glued D i j v) v x ↔ x=i ∨ x=j := by
  constructor
  · rintro ⟨f,hf,a,b,_⟩
    exact new_end hv ⟨f,hf,a,b⟩ hx
  intro h
  refine ⟨_,Finset.mem_insert_self _ _,Finset.mem_insert_self _ _,?_,?_⟩
  · simp [hx,h]
  · intro f hf a _
    exact (Finset.mem_insert.mp hf).resolve_right (fun k => hv (mem_vertices.mpr ⟨f,k,a⟩))

theorem old_side (s : Side D i j) (hv : v ∉ vertices D)
    (hx : x ∈ vertices D) (hy : y ∈ vertices D) (ne : x ≠ y) :
    Side (glued D i j v) x y ↔ Side D x y ∧ ¬Pair i j x y := by
  have ex := old_ne hv hx
  have ey := old_ne hv hy
  constructor
  · rintro ⟨f,hf,a,b,q⟩
    obtain ⟨g,hg,xg,yg⟩ := edge_old s hv hx hy ⟨f,hf,a,b⟩
    have he := q _ (Finset.mem_insert_of_mem hg) xg yg
    subst f
    refine ⟨⟨g,hg,xg,yg,fun l h => q l (Finset.mem_insert_of_mem h)⟩,?_⟩
    intro k
    have eq : ({v,i,j} : Finset V) = g := by
      apply q _ (Finset.mem_insert_self _ _)
      · rcases k with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
      · rcases k with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
    exact hv (mem_vertices.mpr ⟨g,hg,eq ▸ (Finset.mem_insert_self _ _)⟩)
  · rintro ⟨⟨f,hf,a,b,q⟩,k⟩
    refine ⟨f,Finset.mem_insert_of_mem hf,a,b,?_⟩
    intro g hg c d
    rcases Finset.mem_insert.mp hg with h|h
    · subst g
      exfalso
      apply k
      unfold Pair
      simp only [Finset.mem_insert,Finset.mem_singleton] at c d
      grind
    · exact q g h c d

end Oct.Motion.Number
