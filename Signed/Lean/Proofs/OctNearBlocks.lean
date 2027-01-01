import OctNearCloud
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

theorem seek_sites (p : Layout s A P) (hr : 0 < R) (large : ∃ a ∈ P, R < a.scale)
    (hx : x ∈ s) : ∃ b ∈ P, R < b.scale ∧ ∃ w ∈ b.sites, dist x w ≤ 4*(P.length : ℝ)*R := by
  let U : Block → Set Plane := fun b => ↑b.sites
  have sub : ∀ b, (↑b.sites : Set Plane) ⊆ U b := fun _ => Set.Subset.rfl
  exact seek p.tree hr.le sub
    (fun c _ h _ k => part_diam (sites_part c h) (sites_part c k))
    large (cloud_of_site p.tree sub hx)

theorem seek_ink (p : Layout s A P) (hd : 0 < D) (large : ∃ a ∈ P, 64*D < a.scale)
    (hx : x ∈ ink P) : ∃ b ∈ P, 64*D < b.scale ∧ ∃ w ∈ part b, dist x w ≤ 256*(P.length : ℝ)*D := by
  have k := seek p.tree (R:=64*D) (by positivity) sites_part
    (fun _ _ h _ j => part_diam h j) large (ink_cloud.mp hx)
  rw [show (256:ℝ)*P.length*D = 4*P.length*(64*D) by ring]
  exact k

theorem small_diam (p : Layout s A P) (sm : ∀ b ∈ P, b.scale ≤ R)
    (hx : x ∈ ink P) (hy : y ∈ ink P) : dist x y ≤ 4*(P.length : ℝ)*R := by
  have hp := ink_cloud.mp hx
  have hr : 0 ≤ R := by
    obtain ⟨c,hc,_⟩ := hp
    exact c.pos.le.trans (sm c hc)
  rcases cross_bound p.tree hr sites_part (fun _ _ h _ k => part_diam h k) x hp y (ink_cloud.mp hy)
    with d|⟨c,hc,lt,_⟩
  · exact d
  exact (lt.not_ge (sm c hc)).elim

end Oct.NearBlocks

#print axioms Oct.NearBlocks.seek_sites
#print axioms Oct.NearBlocks.seek_ink
#print axioms Oct.NearBlocks.small_diam
