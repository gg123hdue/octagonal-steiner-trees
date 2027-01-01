import MotionEuler
import MotionImage

/-! A saturated active chord family is exactly the edge set of the
ear-grown target mesh. One cut is fixed for each ordered edge. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST
namespace Oct.Motion

namespace Mesh
open Number
variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {a b c : V}

omit [Fintype V] in
theorem edge_iff : Edge T.faces a b ↔ T.shares a b := by
  constructor
  · rintro ⟨f,hf,ha,hb⟩; exact ⟨⟨f,hf⟩,ha,hb⟩
  · rintro ⟨f,ha,hb⟩; exact ⟨_,f.property,ha,hb⟩

structure Atlas (o : T.Cycle) (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p))
    (U : Mesh V) where
  exactSides : T.ExactSides o
  length : ℝ
  pos : 0 < length
  common : ∀ a b, a ≠ b → bottle (T.delta n p) a b = length
  edges : ∀ a b, a ≠ b → (U.shares a b ↔ T.delta n p a b = length)

namespace Atlas
variable (A : Atlas o n p hp U)

theorem len (lt : o.r a < o.r b) (e : U.shares a b) : T.delta n p a b = A.length :=
  (A.edges _ _ (fun k => lt.ne (congrArg o.r k))).mp e

def wall (lt : o.r a < o.r b) (e : U.shares a b) : o.Wall n p hp a b :=
  Classical.choice (o.wall_exists hp lt ((A.common _ _ (fun k => lt.ne (congrArg o.r k))).trans
    (A.len lt e).symm))

include A in
theorem eqLen {i j : V} (w : o.Wall n p hp a b) (v : o.Wall n p hp i j) :
    T.delta n p a b = T.delta n p i j :=
  w.active.symm.trans ((A.common _ _ w.distinct).trans
    ((A.common _ _ v.distinct).symm.trans v.active))

include A in
theorem shares (w : o.Wall n p hp a b) : U.shares a b :=
  (A.edges _ _ w.distinct).mpr (w.active.symm.trans (A.common _ _ w.distinct))

end Atlas

end Mesh

namespace Layout
open Number
variable {M J K : Type} [Fintype M] [Fintype K] [DecidableEq M] [DecidableEq K]
  {z : Layout M J K} {T : Mesh (Labels M K)} {n : ℕ}
  {hp : Positive T.faces (Mesh.placement z.p)} {o : T.Cycle}

theorem Rigid.atlas (h : z.Rigid (o.survey (.inl none) n z.p hp)) (ex : T.ExactSides o) :
    ∃ U, Nonempty (Mesh.Atlas o n z.p hp U) := by
  let V := Labels M K
  let g := o.survey (.inl none) n z.p hp
  obtain ⟨U,l,hl,_,common,edges⟩ := h.cells
  let mk : ℕ × ℕ → Finset V := fun e => {g.order e.1,g.order e.2}
  let S := g.arcs.image mk
  have sub : allEdges U.faces ⊆ S := by
    intro e he
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (mem_edges.mp he).1
    have pair : U.shares a b := Mesh.edge_iff.mp ((pair_edge ne).mp he)
    obtain ⟨e,k⟩ := g.complete a b ne ((common _ _ ne).trans (edges _ _ ne pair).symm)
    refine Finset.mem_image.mpr ⟨e.val,e.property,?_⟩
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Finset.pair_comm _ _
  have count := count_edges U.polygon
  rw [Finset.eq_univ_of_forall U.full,Finset.card_univ] at count
  have upper : S.card ≤ g.arcs.card := Finset.card_image_le
  have sz : g.arcs.card + 3 = 2 * Fintype.card V := h.saturated
  have same : allEdges U.faces = S := Finset.eq_of_subset_of_card_le sub (by
    change (allEdges U.faces).card + 3 = 2 * Fintype.card V at count
    omega)
  refine ⟨U,⟨ex,l,hl,common,fun a b ne => ⟨edges _ _ ne,?_⟩⟩⟩
  intro val
  obtain ⟨e,k⟩ := g.complete a b ne ((common _ _ ne).trans val.symm)
  have mem : mk e.val ∈ allEdges U.faces := by
    rw [same]
    exact Finset.mem_image_of_mem _ e.property
  have link := Mesh.edge_iff.mp ((pair_edge (g.distinct e)).mp mem)
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact link
  · exact Mesh.swap_share link

end Layout
end Oct.Motion
