import MotionShift
import MotionPlaneCore

/-! Infinitesimal translated leaves. The tree being augmented may run
through any number of unshifted terminals, including at internal junctions.
Each positive-disk inequality applies before the final one-sided limit. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology Classical
namespace Oct.Motion.PlaneLift

variable {I : Type} {f : I → Plane} {P : List Plane} {K : List (Plane × Plane)}

def leaves (f : I → Plane) (t : ℝ) (A : List I) (P : List Plane) :=
  A.map (shift t ∘ f) ++ P

def twigs (f : I → Plane) (t : ℝ) (A : List I) (K : List (Plane × Plane)) :=
  A.map (fun i => (f i,shift t (f i))) ++ K

theorem extended (tree : PlaneTree P K) (sites : ∀ i, f i ∈ P) (t : ℝ) (A : List I) :
    PlaneTree (leaves f t A P) (twigs f t A K) := by
  induction A with
  | nil => exact tree
  | cons i A ih =>
    exact ih.grow (List.mem_append_right _ (sites i)) (shift t (f i))

theorem twig_weight (f : I → Plane) (t : ℝ) (A : List I) (K : List (Plane × Plane)) :
    weight dist (twigs f t A K) = (A.length:ℝ)*N (t,t^2) + weight dist K := by
  induction A with
  | nil => simp [twigs]
  | cons i A ih =>
    change weight dist ((f i,shift t (f i))::twigs f t A K) = _
    rw [weight_cons,ih,shift_move,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

variable [Fintype I]

theorem translated_leaves (tree : PlaneTree P K) (sites : ∀ i, f i ∈ P)
    (inj : Function.Injective f) (A : List I) (all : ∀ i, i ∈ A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Straight (shift t ∘ f) (leaves f t A P) (twigs f t A K) := by
  have old : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e : ↥K.toFinset, ∀ i, ∀ s : ℝ,
      line e.val.1 e.val.2 s ≠ shift t (f i) :=
    eventually_all.mpr fun e => eventually_all.mpr fun i => avoid_old _ _ _
  have fresh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, ∀ s ∈ Set.Ico (0:ℝ) 1,
      line (f i) (shift t (f i)) s ≠ shift t (f j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => avoid_new _ _
  filter_upwards [old,fresh] with t h g
  refine ⟨extended tree sites t A,(shift_inj t).comp inj,?_,?_⟩
  · intro i
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,all i,rfl⟩)
  intro e he s hs i
  rcases List.mem_append.mp he with head|tail
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp head
    exact g j i s hs
  exact h ⟨e,List.mem_toFinset.mpr tail⟩ i s

/-- Abstract bound, needed only for the vertex type used in the lift. -/
def DiskLower (I : Type) [DecidableEq I] (a : ℝ) : Prop :=
  ∀ (D : Complex (Copy (Nodes I))) (p : Copy (Nodes I) → Plane), Polygon D →
    Positive D p → ∀ B : Finset (Label D), a * MST.price (labelDist D p) B ≤
      steiner (pathDist D p) (B.image (asPoint D))

theorem via_leaves [DecidableEq I] {a : ℝ} (ha : 0 ≤ a) (disk : DiskLower I a)
    (tree : PlaneTree P K) (sites : ∀ i, f i ∈ P)
    (inj : Function.Injective f) (root : I) (s : Finset I) :
    a * MST.price (planeDist f) s ≤ weight dist K := by
  let A := (Finset.univ : Finset I).toList
  have all (i : I) : i ∈ A := Finset.mem_toList.mpr (Finset.mem_univ i)
  have limit : Tendsto (fun t : ℝ => (A.length:ℝ)*N (t,t^2)+weight dist K)
      (𝓝[>] 0) (𝓝 (weight dist K)) := by
    simpa using (shift_cost.const_mul (A.length:ℝ)).add_const (weight dist K)
  apply ge_of_tendsto limit
  filter_upwards [translated_leaves tree sites inj A all] with t h
  have b := h.bound root ha disk s
  have eq : planeDist (shift t ∘ f) = planeDist f := funext (fun i => funext fun j =>
    shifted_dist t (f i) (f j))
  rwa [eq,twig_weight] at b

end Oct.Motion.PlaneLift
