import OctDirectLocal
import OctPlane

/-! All comparisons are made with the infimum over arbitrary networks
spanning precisely the given labels. Neither intersections nor extra
coincidences are forbidden in a competitor. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Arbor.Skeleton
open Oct.Lattice Oct.Direct Oct.Select Finset
open scoped Classical
variable {M J : Type} (t : Skeleton M J)
local notation "V" => (ℝ × ℝ)

open Oct.Motion Oct.Marked
variable [Fintype M] [Fintype J]

def siteSet (p : Tree.Node M J → V) : Finset Plane :=
  univ.image (fun i : Option M => Plane.mk (p (tip i)))

def sides (p : Tree.Node M J → V) : List (Plane × Plane) :=
  (univ : Finset (M ⊕ J)).toList.map fun i =>
    (Plane.mk (p (t.parent i)),Plane.mk (p (some i)))

theorem join_sides (p : Tree.Node M J → V) (i : Tree.Node M J) :
    Marked.Linked (t.sides p) ⟨p none⟩ ⟨p i⟩ := by
  cases i with
  | none => exact Marked.Linked.self _ _
  | some e =>
    have last (u) : Marked.Linked (t.sides p) ⟨p (t.parent u)⟩ ⟨p (some u)⟩ :=
      linked_edge (List.mem_map.mpr ⟨u,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)
    induction e using t.node_induction with
    | base => simpa only [t.parent_first] using last (t.out none)
    | next j b ih => exact ih.trans (by simpa only [t.parent_child] using last (t.child j b))

theorem sides_network (p : Tree.Node M J → V) :
    Network (siteSet p) (t.sides p) := by
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact (t.join_sides p (tip i)).symm.trans (t.join_sides p (tip j))

theorem value_sides (p : Tree.Node M J → V) :
    weight dist (t.sides p) = mass (t.vec p) := by
  have h : weight dist (t.sides p) =
      ∑ i, dist (Plane.mk (p (t.parent i))) (Plane.mk (p (some i))) := by
    simp [weight,sides,Function.comp_def]
  rw [h]
  exact Finset.sum_congr rfl fun i _ => N_sub_comm _ _

def perturbed (p : Tree.Node M J → V) (m : J → V) (i : Tree.Node M J) :=
  p i + i.elim 0 (off m)

omit [Fintype M] [Fintype J] in
theorem perturbed_marks (p : Tree.Node M J → V) (m : J → V) (i : Option M) :
    perturbed p m (tip i) = p (tip i) := by
  cases i <;>simp [perturbed,off,tip]

omit [Fintype J] in
theorem perturbed_sites (p : Tree.Node M J → V) (m : J → V) :
    siteSet (perturbed p m) = siteSet p := by simp only [siteSet,perturbed_marks]

omit [Fintype M] [Fintype J] in
theorem perturbed_vec (p : Tree.Node M J → V) (m : J → V) :
    t.vec (perturbed p m) = t.vec p + t.motions m := by
  funext e
  change p (some e) + off m e - (p (t.parent e)+(t.parent e).elim 0 (off m)) =
    p (some e) - p (t.parent e) + (off m e - t.tailOff m e)
  have h : (t.parent e).elim 0 (off m) = t.tailOff m e := by
    unfold parent tailOff
    cases t.out.symm e <;> rfl
  rw [h]
  abel

theorem primary {p : Tree.Node M J → V}
    (h : mass (t.vec p) = steiner dist (siteSet p)) :
    ∀ m, mass (t.vec p) ≤ mass (t.vec p + t.motions m) := by
  intro m
  have tr : Travel (dist : Plane → Plane → ℝ) :=
    ⟨dist_self,dist_comm,fun _ _ => dist_nonneg,dist_triangle⟩
  have b := steiner_le tr (t.sides_network (perturbed p m))
  rw [perturbed_sites,value_sides,perturbed_vec] at b
  exact h.trans_le b

/-- The direct secondary selection criterion on the trivalent stratum. -/
theorem planar_formula [Nonempty J] {p : Tree.Node M J → V}
    (positive : ∀ e, p (some e) ≠ p (t.parent e))
    (shortest : mass (t.vec p) = steiner dist (siteSet p))
    (tie : t.Minor (t.vec p)) :
    ∃ (R : Tree M J) (F : V → V) (s : ℝ), R.outgoing=t.out ∧ Move F ∧
      0 ≤ s ∧ s ≤ 1 ∧ ∀ i, F (p i - p none) = R.nodePoint s (N ∘ t.vec p) i := by
  have opt := t.primary shortest
  exact t.direct_shape (fun i => (N_pos_iff _).mpr (sub_ne_zero.mpr (positive i)))
    opt (t.local_to_global opt tie)

end Oct.Arbor.Skeleton

#print axioms Oct.Arbor.Skeleton.planar_formula
