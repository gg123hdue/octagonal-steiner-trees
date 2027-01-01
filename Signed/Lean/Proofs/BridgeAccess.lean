import BridgeCollar
import MarkedRadial
/-! Access to the bare cross in a genuine disk. Every auxiliary label is available for a bottleneck shortcut. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → Site} {home : Option M ↪ Label A.faces}
variable {lift : Node M J → A.Pt} {O : Site} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

namespace Limit
open Collapse

variable [Fintype M] [Fintype J] [Finite W]
  (h : Limit T A p home lift O t len)
include h


theorem connect (g : Joins h.bonds e x y) (inside : A.Interior x) :
    Admits A p x y ∧ A.oct p x y = len e := by
  obtain ⟨u,path⟩ := h.arm_path e
  refine ⟨?_,?_⟩
  · suffices ∃ u, Strand A p x y u by
      obtain ⟨u,k⟩ := this
      exact ⟨u,h.actual g (.inl inside) k⟩
    unfold Joins bonds at g
    rcases g with eq|eq
    · obtain ⟨a,b⟩ := Prod.mk.inj eq
      rw [a,b] at path
      exact ⟨u,path⟩
    · obtain ⟨a,b⟩ := Prod.mk.inj eq
      rw [a,b] at path
      exact ⟨_,path.reverse⟩
  · have price := h.arm_price e
    unfold Joins bonds at g
    rcases g with eq|eq
    · obtain ⟨a,b⟩ := Prod.mk.inj eq
      rwa [a,b] at price
    · obtain ⟨a,b⟩ := Prod.mk.inj eq
      rwa [a,b,A.oct_symm] at price

omit [Finite W] in
theorem endpoint (i : Option M) : h.fibres.mark i = asPoint A.faces (home i) := h.labels i

theorem spoke (inside : A.Interior x)
    (root : h.fibres.dst (h.fibres.T.outgoing none) = x)
    (children : ∀ i, h.fibres.src (.inl i)=x) (i : Option M) :
    Admits A p x (asPoint A.faces (home i)) ∧
    A.oct p x (asPoint A.faces (home i)) = h.drawing.radius i := by
  rw [← h.endpoint]
  apply h.connect (e:=h.fibres.markEdge i) _ inside
  cases i with
  | none =>
    right
    rw [bonds,Fibres.markEdge,Fibres.src_root,root]
  | some i =>
    left
    rw [bonds,Fibres.markEdge,children,Fibres.dst]

theorem access :
    Fibres.Access h.drawing (labelDist A.faces (dev p)) home := by
  refine ⟨fun _ _ => A.oct_symm _ _ _,?_,?_⟩
  · intro c many i j
    obtain ⟨all,how,_,_⟩ := h.minimality.all_at many
    obtain ⟨v⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    have hx : A.Interior c := h.centre ⟨⟨v,all v⟩⟩
    have rad := h.spoke hx (h.minimality.root_at many) (h.minimality.link_at many).2.1
    rw [← (rad i).2,← (rad j).2,A.oct_symm p c (asPoint A.faces (home i))]
    exact A.oct_triangle p _ _ _
  · intro c many i j _
    obtain ⟨all,how,_,_⟩ := h.minimality.all_at many
    obtain ⟨v⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    have hx : A.Interior c := h.centre ⟨⟨v,all v⟩⟩
    have rad := h.spoke hx (h.minimality.root_at many) (h.minimality.link_at many).2.1
    obtain ⟨⟨_,l⟩,le⟩ := rad i
    obtain ⟨⟨_,r⟩,re⟩ := rad j
    rw [← le,← re,Fibres.Drawing.tip,Fibres.Drawing.tip,h.endpoint,h.endpoint]
    exact Marked.radial h.pos hx l r

end Limit

end Oct.Bridge.Rooted
