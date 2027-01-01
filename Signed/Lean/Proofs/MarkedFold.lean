import MarkedZero
import OctRename

/-!
Contraction of a pair of labels at the same developed position. The map
is defined on actual barycentric coefficients. On every individual closed
face it maps onto the corresponding image simplex, including the face
that is collapsed to a segment.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane} {a U : Finset V}
  {i j k : V} {x y : V → ℝ}

/-- Identify j with i, leaving all other names intact. -/
def fuse (i j : V) (k : V) := if k=j then i else k
def fuseW (i j : V) (x : V → ℝ) (k : V) :=
  if k=j then 0 else if k=i then x i+x j else x k

theorem fuse_mem : k ∈ a.image (fuse i j) ↔ (k=i ∧ j ∈ a) ∨ (k≠j ∧ k ∈ a) := by
  rw [mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    by_cases h : u=j
    · subst u;simp [fuse,hu]
    · exact Or.inr (by simp [fuse,h,hu])
  · rintro (⟨rfl,h⟩|⟨h,k⟩)
    · exact ⟨j,h,by simp [fuse]⟩
    · exact ⟨_,k,by simp [fuse,h]⟩

theorem no_j (ij : i≠j) (a : Finset V) : j ∉ a.image (fuse i j) := by
  simp only [fuse_mem]
  grind

theorem fuse_on (h : j ∉ a) (i : V) : a.image (fuse i j) = a := by
  ext k
  rw [fuse_mem]
  grind

theorem fuse_coord (eq : p i=p j) (x : V) : p (fuse i j x) = p x := by
  by_cases h : x=j <;> simp [fuse,h,eq]

theorem fuse_inj (h : i ∉ a) (j : V) : Set.InjOn (fuse i j) (↑a) := by
  intro u hu v hv eq
  change u ∈ a at hu
  change v ∈ a at hv
  unfold fuse at eq
  split_ifs at eq <;> grind

theorem pair_sum {Y : Type*} [AddCommMonoid Y] (ij : i≠j)
    (hi : i ∈ U) (hj : j ∈ U) (l r : V → Y)
    (onPair : l i+l j=r i+r j) (away : ∀ k, k≠i → k≠j → l k=r k) :
    ∑ k ∈ U, l k = ∑ k ∈ U, r k := by
  let W := (U.erase i).erase j
  have ins : insert i (insert j W) = U := by
    unfold W
    rw [insert_erase (mem_erase.mpr ⟨ij.symm,hj⟩),insert_erase hi]
  have out : i ∉ insert j W := by simp [W,ij]
  have eq : ∑ k ∈ W, l k = ∑ k ∈ W, r k := by
    apply sum_congr rfl
    intro k hk
    exact away k (mem_erase.mp (mem_of_mem_erase hk)).1 (mem_erase.mp hk).1
  have jw : j ∉ W := notMem_erase _ _
  rw [← ins,sum_insert out,sum_insert out,sum_insert jw,sum_insert jw,
    ← add_assoc,← add_assoc,onPair,eq]

theorem fuse_simplex (ij : i≠j) (hx : x ∈ simplex a) :
    fuseW i j x ∈ simplex (a.image (fuse i j)) := by
  let U := insert i (insert j a)
  have au : a ⊆ U := (subset_insert j a).trans (subset_insert _ _)
  have sub : a.image (fuse i j) ⊆ U := by
    intro k hk
    rw [fuse_mem] at hk
    simp only [U,mem_insert];grind
  have eq : ∑ k ∈ U, fuseW i j x k = ∑ k ∈ U, x k := by
    apply pair_sum ij (by simp [U]) (by simp [U])
    · simp [fuseW,ij]
    · intro k h g;simp [fuseW,h,g]
  have zero : ∀ k, k ∉ a.image (fuse i j) → fuseW i j x k=0 := by
    intro k hk
    rw [fuse_mem] at hk
    by_cases kj : k=j
    · simp [fuseW,kj]
    have no : k ∉ a := fun h => hk (Or.inr ⟨kj,h⟩)
    by_cases ki : k=i
    · subst k
      have nj : j ∉ a := fun h => hk (Or.inl ⟨rfl,h⟩)
      simp [fuseW,hx.2.1 _ no,hx.2.1 _ nj]
    · simp [fuseW,kj,ki,hx.2.1 _ no]
  refine ⟨?_,zero,?_⟩
  · intro k
    unfold fuseW
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hx.1 i) (hx.1 j)
    · exact hx.1 k
  · rw [sum_subset sub (fun k _ hk => zero k hk),eq]
    exact (simplex_subset au hx).2.2

theorem fuse_value (ij : i≠j) (zero : p i=p j) (hx : x ∈ simplex a) :
    evaluate p (a.image (fuse i j)) (fuseW i j x) = evaluate p a x := by
  let U := insert i (insert j a)
  have au : a ⊆ U := (subset_insert j a).trans (subset_insert _ _)
  have sub : a.image (fuse i j) ⊆ U := by
    intro k hk
    rw [fuse_mem] at hk
    simp only [U,mem_insert];grind
  rw [evaluate_subset p sub (fuse_simplex ij hx),evaluate_subset p au hx]
  apply Plane.ext
  apply pair_sum ij (by simp [U]) (by simp [U])
  · simp [fuseW,ij,zero,add_smul]
  · intro k h g;simp [fuseW,h,g]

theorem fuse_preimage (ij : i≠j) (hy : y ∈ simplex (a.image (fuse i j))) :
    ∃ x ∈ simplex a, fuseW i j x=y := by
  have hj := hy.2.1 j (no_j ij a)
  by_cases hi : i ∈ a
  · have sub : a.image (fuse i j) ⊆ a := by
      intro k hk
      rw [fuse_mem] at hk
      grind
    refine ⟨y,simplex_subset sub hy,?_⟩
    funext k
    by_cases h : k=j <;> simp [fuseW,h,hj]
    intro eq;rw [eq]
  · have id : (a.image (fuse i j)).image (fuse j i) = a := by
      ext k
      simp only [fuse_mem]
      grind
    refine ⟨fuseW j i y,by rw [← id];exact fuse_simplex ij.symm hy,?_⟩
    funext k
    by_cases h : k=j
    · simp [fuseW,h,hj]
    by_cases k' : k=i
    · simp [fuseW,k',ij,ij.symm,hj]
    · simp [fuseW,h,k']

def fusePoint (D : Complex V) (ij : i≠j) (x : Point D) :
    Point (relabel D (fuse i j)) :=
  ⟨fuseW i j x.val,by
    obtain ⟨a,ha,hx⟩ := x.property
    exact ⟨_,mem_image_of_mem _ ha,fuse_simplex ij hx⟩⟩

def fuseLabel (D : Complex V) (i j : V) (x : Label D) : Label (relabel D (fuse i j)) :=
  ⟨fuse i j x.val,by rw [vertices_relabel];exact mem_image_of_mem _ x.property⟩

theorem fuse_mark (ij : i≠j) (x : Label D) :
    fusePoint D ij (asPoint _ x) = asPoint _ (fuseLabel D i j x) := by
  apply Subtype.ext
  funext k
  change fuseW i j (dirac x.val) k = dirac (fuse i j x.val) k
  simp only [fuseW,dirac,fuse]
  split_ifs <;> grind

theorem fuse_dev (ij : i≠j) (zero : p i=p j) (x : Point D) :
    develop (relabel D (fuse i j)) p (fusePoint D ij x) = develop D p x := by
  rw [develop,develop,vertices_relabel]
  exact fuse_value ij zero (simplex_point x)

end Oct.Marked
