import MarkedChart

/-!
Name the corners of a two-triangle patch and track the exterior incidences
under a change of diagonal. The two triangles use the unordered vertex
sets {i,j,u} and {i,j,v}. Here v is the point in the interior of ij.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {i j u v : V} {t : ℝ}

def tri (i j k : V) : Finset V := {i,j,k}

theorem tri_switch (i j k : V) : tri j i k = tri i j k := by ext;simp [tri];grind

theorem tri_shift (i j k : V) : tri j k i = tri i j k := by ext;simp [tri];grind

theorem tri_ends (i j k : V) : insert k ({i,j} : Finset V) = tri i j k := by
  ext;simp [tri];grind

def rest (D : Complex V) (i j u v : V) := D \ ({tri i j v,tri i j u} : Complex V)
def revised (D : Complex V) (i j u v : V) :=
  rest D i j u v ∪ ({tri i v u,tri v j u} : Complex V)

structure Quad (D : Complex V) (p : V → Plane) (i j u v : V) (t : ℝ) : Prop where
  disk : Polygon D
  first : tri i j u ∈ D
  second : tri i j v ∈ D
  diff : u≠v
  between : t ∈ Set.Ioo (0:ℝ) 1
  on_side : p v = line (p i) (p j) t

namespace Quad
theorem ne (q : Quad D p i j u v t) : i≠j ∧ i≠u ∧ i≠v ∧ j≠u ∧ j≠v ∧ u≠v := by
  have n := three_distinct (i:=i) (j:=j) (k:=u) (q.disk.card _ q.first) rfl
  have m := three_distinct (i:=i) (j:=j) (k:=v) (q.disk.card _ q.second) rfl
  exact ⟨n.1,n.2.1,m.2.1,n.2.2,m.2.2,q.diff⟩

theorem different (q : Quad D p i j u v t) : tri i j u ≠ tri i j v := by
  intro h
  have hv : u ∈ tri i j v := h ▸ (show u ∈ tri i j u by simp [tri])
  have n := q.ne
  simp only [tri,mem_insert,mem_singleton] at hv
  grind

theorem hinge (q : Quad D p i j u v t) : Hinge (tri i j u) {i,j} v := by
  have n := q.ne
  refine ⟨q.disk.card _ q.first,by simp [n.1],?_,?_⟩
  · rw [← tri_ends]; exact subset_insert _ _
  · simp only [tri,mem_insert,mem_singleton];grind

theorem pair_eq (i j u v : V) :
    flap (tri i j u) {i,j} v = {tri i j v,tri i j u} := by rw [flap,tri_ends]

theorem sub (q : Quad D p i j u v t) : flap (tri i j u) {i,j} v ⊆ D := by
  rw [pair_eq]
  exact insert_subset q.second (singleton_subset_iff.mpr q.first)

theorem separated (q : Quad D p i j u v t) {a : Finset V} (ha : a ∈ rest D i j u v) :
    ¬ (v ∈ a ∧ u ∈ a) := by
  rw [rest,← pair_eq] at ha
  have h := (q.hinge.context q.disk q.sub ha).2
  rintro ⟨hv,hu⟩
  have w := h hv _ hu (show u ∈ tri i j u by simp [tri])
  have n := q.ne
  simp only [mem_insert,mem_singleton] at w
  grind

theorem split (q : Quad D p i j u v t) :
    splitAt {tri i j u} {i,j} v = {tri i v u,tri v j u} := by
  have n := q.ne
  have e₁ : (tri i j u).erase i = {j,u} := by ext; simp [tri];grind
  have e₂ : (tri i j u).erase j = {i,u} := by ext; simp [tri];grind
  simp only [splitAt,singleton_biUnion,q.hinge.inc,ite_true,image_insert,image_singleton,e₁,e₂]
  have a : ({v,i,u} : Finset V) = tri i v u := tri_switch _ _ _
  rw [a,pair_comm]; rfl

theorem same (q : Quad D p i j u v t) : SameDisk D (revised D i j u v) p := by
  have a := q.hinge.flip_line q.disk q.sub q.between q.on_side
  rw [pair_eq,q.split] at a
  exact a

theorem rev (q : Quad D p i j u v t) : Quad D p j i u v (1-t) :=
  ⟨q.disk,tri_switch i j u ▸ q.first,tri_switch i j v ▸ q.second,q.diff,
    ⟨by linarith [q.between.2],by linarith [q.between.1]⟩,
    q.on_side.trans (line_reverse _ _ _).symm⟩

theorem revised_rev (D : Complex V) (i j u v : V) :
    revised D j i u v = revised D i j u v := by
  rw [revised,revised,rest,rest,tri_switch i j u,tri_switch i j v,
      tri_switch v j u,tri_switch i v u,pair_comm (tri v j u)]

theorem disjoint (q : Quad D p i j u v t) :
    tri i v u ∉ rest D i j u v ∧ tri v j u ∉ rest D i j u v ∧ tri i v u ≠ tri v j u := by
  have n := q.ne
  refine ⟨fun h => q.separated h (by simp [tri]),fun h => q.separated h (by simp [tri]),?_⟩
  intro h
  have hv : i ∈ tri v j u := h ▸ (show i ∈ tri i v u by simp [tri])
  simp only [tri,mem_insert,mem_singleton] at hv
  grind

end Quad
end Oct.Marked
