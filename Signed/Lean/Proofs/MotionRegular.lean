import MotionSegment
import MotionNetwork

/-! Uniform trivalent trees in positive disks. The input concerns only
the original tree. Nearby competitors are constructed independently of
the Steiner minimization theorem. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Filter
open scoped Topology
namespace Oct.Motion

variable {M J K : Type} [Fintype M] [Fintype J]

theorem ray_cont (c : Colour) : Continuous (fun t : ℝ => ray t c) := by
  have h : (fun t : ℝ => ray t c) = (fun t => ray 0 c + (t-0) • (ray 1 c - ray 0 c)) :=
    funext (fun t => ray_affine 0 t c)
  rw [h]
  exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

theorem Tree.node_cont (T : Tree M J) (i : Tree.Node M J) :
    Continuous (fun w : Tree.Parameters M J => T.nodePoint w.2 w.1 i) := by
  rcases i with _ | i
  · exact continuous_const
  apply (T.integrate i).continuous_of_finiteDimensional.comp
    (f:=fun w : Tree.Parameters M J => T.diff w.2 w.1)
  exact continuous_pi fun e => (continuous_const.mul ((continuous_apply e).comp continuous_fst)).smul
    ((ray_cont (T.colour e)).comp continuous_snd)

namespace Layout
variable [DecidableEq M] [DecidableEq K] (z : Layout M J K) (T : Mesh (Labels M K))

def terminals : Finset T.Pt := (marked M K).map ⟨T.atLabel,T.at_inj⟩

def bill (q : Labels M K → XY) := steiner (T.oct q) (terminals T)

def cost := ∑ e, N (z.T.diff z.s z.l e)

omit [DecidableEq M] [DecidableEq K] in
theorem cost_eq : z.cost = ∑ e, z.l e :=
  z.T.cost z.lo z.hi z.l (fun e => (z.positive e).le)

/-- Only the original open edges and junctions must be interior. No
extra assumption about a neighbourhood of other parameters is made.
Pairwise disjoint edge interiors are not needed for this implication. -/
structure Regular where
  site : Tree.Node M J → T.Pt
  root : site none = T.atLabel (.inl none)
  mark : ∀ m, site (some (.inl m)) = T.atLabel (.inl (some m))
  inner : ∀ j, T.Interior (site (some (.inr j)))
  developed : ∀ j, T.coords z.p (site (some (.inr j))) = z.T.position z.s (.inr j) z.l
  straight : ∀ e, ∃ u, T.StraightEdge z.p (site (z.T.parent e)) (site (some e)) u

abbrev State (M J K : Type) := (Labels M K → XY) × Tree.Parameters M J
def centre : State M J K := (z.p,z.l,z.s)
def target (w : State M J K) (i : Tree.Node M J) := z.T.nodePoint w.2.2 w.2.1 i
def matchesMarks (w : State M J K) : Prop :=
  w.1 (.inl none) = 0 ∧ ∀ m, w.1 (.inl (some m)) = z.T.leaf w.2.2 w.2.1 m

namespace Regular
variable {z T} (h : z.Regular T)

omit [Fintype M] [Fintype J] in
theorem centre_eq (i : Tree.Node M J) : T.coords z.p (h.site i) = z.target z.centre i := by
  rcases i with _ | m|j
  · rw [h.root,T.at_coords]; rfl
  · rw [h.mark,T.at_coords]; rfl
  · exact h.developed j

omit [Fintype M] [Fintype J] in
theorem loc (i : Tree.Node M J) : T.Interior (h.site i) ∨ ∃ a, h.site i = T.atLabel a := by
  rcases i with _ | m|j
  · exact Or.inr ⟨_,h.root⟩
  · exact Or.inr ⟨_,h.mark m⟩
  · exact Or.inl (h.inner j)

omit [Fintype M] [Fintype J] in
theorem correct (w : State M J K) (hw : z.matchesMarks w) (i : Tree.Node M J)
    (a : Labels M K) (ha : h.site i = T.atLabel a) : w.1 a = z.target w i := by
  rcases i with _ | m|j
  · rw [T.at_inj (ha.symm.trans h.root)]
    exact hw.1
  · rw [T.at_inj (ha.symm.trans (h.mark m))]
    exact hw.2 m
  · exact ((h.inner j).1 a ha).elim

theorem lift_sites (hp : Positive T.faces (Mesh.placement z.p)) :
    ∀ᶠ w in 𝓝 z.centre, z.matchesMarks w →
      ∃ Y : Tree.Node M J → T.Pt, ∀ i, T.Lift w.1 (h.site i) (z.target w i) (Y i) := by
  have near (i : Tree.Node M J) : ∀ᶠ w in 𝓝 z.centre,
      z.matchesMarks w → ∃ y, T.Lift w.1 (h.site i) (z.target w i) y := by
    have c : Continuous (fun w : State M J K => (w.1,z.target w i)) :=
      continuous_fst.prodMk ((z.T.node_cont i).comp continuous_snd)
    have q := T.lift_node z.p hp (h.loc i)
    rw [h.centre_eq] at q
    filter_upwards [(c.tendsto z.centre).eventually q] with w hw u
    exact hw (h.correct w u i)
  filter_upwards [eventually_all.mpr near] with w hw u
  choose Y hY using (fun i => hw i u)
  exact ⟨Y,hY⟩

variable [Fintype K]

theorem lift_edges (hp : Positive T.faces (Mesh.placement z.p)) :
    ∀ᶠ w in 𝓝 z.centre, ∀ e X Y,
      T.Lift w.1 (h.site (z.T.parent e)) (z.target w (z.T.parent e)) X →
      T.Lift w.1 (h.site (some e)) (z.target w (some e)) Y →
      T.oct w.1 X Y ≤ N (z.T.diff w.2.2 w.2.1 e) := by
  refine eventually_all.mpr fun e => ?_
  obtain ⟨u,hu⟩ := h.straight e
  have q := T.lift_edge z.p hp hu
  rw [h.centre_eq,h.centre_eq] at q
  have c : Continuous (fun w : State M J K =>
      (w.1,z.target w (z.T.parent e),z.target w (some e))) :=
    continuous_fst.prodMk (((z.T.node_cont _).comp continuous_snd).prodMk
      ((z.T.node_cont _).comp continuous_snd))
  filter_upwards [(c.tendsto z.centre).eventually q] with w hw X Y hx hy
  rw [← z.T.difference,N_sub_comm]
  exact hw X Y hx hy

include h in
theorem bill_le (hp : Positive T.faces (Mesh.placement z.p)) :
    ∀ᶠ w in 𝓝 z.centre, z.matchesMarks w →
      bill T w.1 ≤ ∑ e, N (z.T.diff w.2.2 w.2.1 e) := by
  filter_upwards [h.lift_sites hp,h.lift_edges hp] with w sites edges k
  obtain ⟨Y,hy⟩ := sites k
  refine z.T.cost_le Y (T.polygon.travel _) _ ?_ _ (fun e => edges e _ _ (hy _) (hy _))
  intro x hx
  obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
  rcases a with _|a
  · exact ⟨none,(hy none).2.1 _ h.root⟩
  · exact ⟨some (.inl a),(hy _).2.1 _ (h.mark a)⟩

end Regular
end Layout
end Oct.Motion
