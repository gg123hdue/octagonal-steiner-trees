import MotionSegment
import MotionChart

/-! The chord chart for a strictly convex comparison norm, stable
under perturbations of both endpoints and the development. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion
namespace Mesh
variable {V : Type} [DecidableEq V] (T : Mesh V) (n : ℕ) (p : V → XY)

theorem near_smooth_pair (hp : Positive T.faces (placement p)) (x : T.Pt)
    (f g : Face T.faces) :
    ∀ᶠ w : Triple V in 𝓝 (p,T.coords p x,T.coords p x), ∀ u v : T.Pt,
      u ∈ panel T.faces f → v ∈ panel T.faces g →
      T.Lift w.1 x w.2.1 u → T.Star x v → T.coords w.1 v = w.2.2 →
      T.rho n w.1 u v = G n (w.2.1 - w.2.2) := by
  by_cases hfg : f = g
  · subst g
    refine Eventually.of_forall fun w u v hu hv h _ e => ?_
    rw [T.on_panel n w.1 hu hv,h.2.2,e]
  by_cases hf : x ∈ panel T.faces f
  case neg => exact Eventually.of_forall fun _ _ _ a _ h => (hf (T.star_cover h.1 a)).elim
  by_cases hg : x ∈ panel T.faces g
  case neg => exact Eventually.of_forall fun _ _ _ _ b _ h => (hg (T.star_cover h b)).elim
  by_cases label : ∃ i, x = T.atLabel i
  · obtain ⟨i,rfl⟩ := label
    refine Eventually.of_forall fun w u v _ hv h _ e => ?_
    rw [T.on_panel n w.1 (show u ∈ panel T.faces g by rwa [h.2.1 i rfl]) hv,h.2.2,e]
  obtain ⟨i,j,ne,hi,hj⟩ := T.two_positive x (not_exists.mp label)
  have ia := T.pos_mem hf hi
  have ja := T.pos_mem hf hj
  have ib := T.pos_mem hg hi
  have jb := T.pos_mem hg hj
  have h := T.edge_ne p hp ne ia ja
  have inside : (Axis.construct h).along (T.coords p x) ∈ Set.Ioo (0:ℝ) 1 := by
    obtain ⟨sum,eq⟩ := T.side_coords p hfg ne ia ja ib jb hf hg
    rw [eq,Axis.foot_along]
    exact ⟨hj,by linarith⟩
  have c (i : V) : Continuous (fun w : Triple V => w.1 i) :=
    (continuous_apply i).comp continuous_fst
  let o : Triple V := (p,T.coords p x,T.coords p x)
  filter_upwards [(continuous_fst.tendsto o).eventually (T.positive_near p hp),
    foot_near (c i) (c j) continuous_snd.fst (o:=o) h inside,
    foot_near (c i) (c j) continuous_snd.snd (o:=o) h inside] with w pos a b u v hu hv k _ e
  rw [← k.2.2,← e]
  apply (T.through_side n w.1 pos hfg ne ia ja ib jb hu hv
    (Axis.construct (T.edge_ne w.1 pos ne ia ja)) ?_ ?_).symm
  · rw [k.2.2]; exact a
  · rw [e]; exact b

theorem near_smooth_star (hp : Positive T.faces (placement p)) (x : T.Pt) :
    ∀ᶠ w : Triple V in 𝓝 (p,T.coords p x,T.coords p x), ∀ u v : T.Pt,
      T.Lift w.1 x w.2.1 u → T.Star x v → T.coords w.1 v = w.2.2 →
      T.rho n w.1 u v = G n (w.2.1 - w.2.2) := by
  have near := eventually_all.mpr fun f => eventually_all.mpr (T.near_smooth_pair n p hp x f)
  filter_upwards [near] with w h u v
  obtain ⟨f,hf⟩ := panel_cover u
  obtain ⟨g,hg⟩ := panel_cover v
  exact h f g u v hf hg

end Mesh
end Oct.Motion
