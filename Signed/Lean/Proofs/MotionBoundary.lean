import MotionOrder
import MotionDisk

/-! No ordering or graph planarity hypothesis is needed by the final
statement. The test restriction only refers to actual single-face sides. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST
open scoped Topology
namespace Oct.Motion

namespace Number.Circular
variable {V : Type} [DecidableEq V] {D : Complex V} (c : Circular D)

def beginAt (t : V) (ht : t ∈ vertices D) : Circular D := by
  let n := (vertices D).card
  let r := c.r t
  have hr := c.bound _ ht
  refine ⟨fun i => rotate n r (c.r i), c.many, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => rotate_bound (c.bound _ hi)
  · exact fun i hi j hj h =>
      c.inj _ hi _ hj (rotate_inj hr (c.bound _ hi) (c.bound _ hj) h)
  · intro i hi j hj ne
    exact (c.contact _ hi _ hj ne).trans
      (rotate_near hr (c.bound _ hi) (c.bound _ hj)).symm
  · intro i j k l a b u v w
    obtain ⟨hi,hk⟩ := edge_vertices a
    obtain ⟨hj,hl⟩ := edge_vertices b
    rcases rotate_four hr (c.bound _ hi) (c.bound _ hj) (c.bound _ hk) (c.bound _ hl)
      u v w with ⟨s,t,p⟩|⟨s,t,p⟩|⟨s,t,p⟩|⟨s,t,p⟩
    · exact c.planar _ _ _ _ a b s t p
    · exact c.planar _ _ _ _ b (edge_swap a) s t p
    · exact c.planar _ _ _ _ (edge_swap a) (edge_swap b) s t p
    · exact c.planar _ _ _ _ (edge_swap b) a s t p

theorem begin_zero (t : V) (ht : t ∈ vertices D) : (c.beginAt t ht).r t = 0 :=
  rotate_zero _ _

end Number.Circular

namespace Mesh
open Number
variable {V : Type} [DecidableEq V] [Fintype V] (T : Mesh V)

def ExactSides (c : T.Cycle) : Prop := ∀ x y, x ≠ y →
    (Side T.faces x y ↔ Near (Fintype.card V) (c.r x) (c.r y))

theorem cycle_from (root : V) : ∃ c : T.Cycle, c.r root = 0 ∧ T.ExactSides c := by
  obtain ⟨a⟩ := order_exists T.polygon
  let k := a.beginAt root (T.full root)
  have h : (vertices T.faces).card = Fintype.card V := by
    rw [Finset.eq_univ_of_forall T.full,Finset.card_univ]
  have old {x y : V} (e : T.shares x y) : Edge T.faces x y := by
    obtain ⟨f,hi,hj⟩ := e
    exact ⟨f.val,f.property,hi,hj⟩
  let c : T.Cycle :=
    ⟨k.r, fun x y => k.inj _ (T.full x) _ (T.full y),
      fun x => (k.bound _ (T.full x)).trans_eq h,
      fun i j k' l e f => k.planar i j k' l (old e) (old f)⟩
  refine ⟨c,a.begin_zero root (T.full root),fun x y ne => ?_⟩
  rw [← h]
  exact k.contact _ (T.full x) _ (T.full y) ne

end Mesh

namespace Layout
open Number
variable {M J K : Type} [Fintype M] [Fintype J] [Fintype K]
  [DecidableEq M] [DecidableEq K] (z : Layout M J K) (T : Mesh (Labels M K))
  (n : ℕ) (U : Set (Tree.Parameters M J)) (α ε : ℝ) (D : (Labels M K → XY) → ℝ)

/-- Test sets use the exposed sides of the original polygon. -/
def Omits (S : Finset (Labels M K × Labels M K)) : Prop :=
  ∀ i j, Side T.faces i j → i ∈ marked M K → j ∉ marked M K →
    (i,j) ∉ S ∧ (j,i) ∉ S

def Admissible : Prop :=
  (∀ v : Labels M K → XY,
    (∀ᶠ t in 𝓝 (0 : ℝ), z.Feasible U (z.p + t • v)) →
      ∃ c : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), D z.p + t * c ≤ D (z.p + t • v)) ∨
  ∃ (S : Finset (Labels M K × Labels M K)) (h : S.Nonempty), Omits T S ∧
    ∀ a, D a = least (bottle (T.delta n a)) S h

def value (a : Labels M K → XY) :=
  α * mass (bottle (T.delta n a)) (marked M K) + ε * D a

def Maximum : Prop :=
  ∀ᶠ a in 𝓝 z.p, z.Feasible U a →
    value T n α ε D a ≤ value T n α ε D z.p ∧
    (value T n α ε D a = value T n α ε D z.p → radii a ≤ radii z.p)

/-- Comparison-level theorem for all positive ear-grown polygons.
The root and other marks are the leaves of the supplied signed tree.
There is no chamber, level, dimension, or planarity hypothesis. -/
theorem rank_polygon (hp : Positive T.faces (Mesh.placement z.p))
    (hu : U ∈ 𝓝 (z.l,z.s)) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (hd : z.Admissible T n U D) (hm : z.Maximum T n U α ε D)
    (hmk : 2 ≤ Fintype.card M) :
    ∃ c : T.Cycle, c.r (.inl none) = 0 ∧ T.ExactSides c ∧
      z.Rigid (c.survey (.inl none) n z.p hp) := by
  obtain ⟨c,base,bnd⟩ := T.cycle_from (.inl none)
  refine ⟨c,base,bnd,?_⟩
  rcases hd with aff | ⟨S,hs,omit',least'⟩
  · exact z.disk c base n hp U α ε D ∅ hu ha he (Or.inl aff)
      (fun _ _ _ _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) hm hmk
  · apply z.disk c base n hp U α ε D S hu ha he (Or.inr ⟨hs,least'⟩) _ hm hmk
    intro i hi a b
    change c.order (.inl none) i ∈ marked M K at a
    change c.order (.inl none) (i+1) ∉ marked M K at b
    refine omit' _ _ ?_ a b
    have ne : c.order (.inl none) i ≠ c.order (.inl none) (i+1) := fun e => b (e ▸ a)
    apply (bnd _ _ ne).mpr
    rw [c.order_eq _ (by omega : i < Fintype.card (Labels M K)), c.order_eq _ hi]
    exact Or.inl rfl

end Layout
end Oct.Motion
