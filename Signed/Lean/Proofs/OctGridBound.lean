import OctGridSample
import OctNearEnd

/-! The induced patch is uniformly close in both directions to the
large block. A first junction supplies a separated terminal witness. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace Oct.GridProof
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}


theorem origin_site (i : Grid) : Switch.pt (start i) ∈ (atGrid i).sites := by
  have h := site (atGrid i) (show p₀ ∈ Model.six by simp [Model.six])
  simpa only [show (atGrid i).place p₀=Switch.pt (start i) by apply Plane.ext; simp [atGrid,Switch.shift,Block.place,p₀,Switch.pt]] using h

theorem neighbour_bridge (e : Adj i j) : ∃ x ∈ (atGrid i).sites, x ∈ (atGrid j).sites := by
  obtain ⟨z,co⟩ := joined_tiles e
  have m : z ∈ tile i ∩ tile j := by rw [co];simp
  refine ⟨Switch.pt z,?_,?_⟩
  · rw [show (atGrid i).sites=(tile i).image Switch.pt from I_sites ..]
    exact mem_image_of_mem _ (mem_inter.mp m).1
  rw [show (atGrid j).sites=(tile j).image Switch.pt from I_sites ..]
  exact mem_image_of_mem _ (mem_inter.mp m).2

theorem step_gap {w : Grid} (e : admissible C w) (hz : z ∈ part (atGrid w)) :
    ∃ i ∈ C, dist z (centre i) ≤ 8 := by
  obtain ⟨i,mi,h⟩ := e
  refine ⟨i,mi,?_⟩
  have origin : centre i ∈ part (atGrid (twice i)) := sites_part _ (origin_site _)
  rcases h with rfl|⟨j,_,link,rfl⟩
  · have d := NearBlocks.part_diam hz origin
    change dist z (centre i) ≤ 4*1 at d;linarith
  have next : Adj (twice i) (i+j) := by
    simp only [twice,Adj,Prod.fst_add,Prod.snd_add] at link ⊢;omega
  obtain ⟨x,sx,sy⟩ := neighbour_bridge next
  have a := NearBlocks.part_diam hz (sites_part _ sy)
  have b := NearBlocks.part_diam (sites_part _ sx) origin
  change dist z x ≤ 4*1 at a
  change dist x (centre i) ≤ 4*1 at b
  linarith [dist_triangle z x (centre i)]

theorem Patch.close {S : Finset Grid} (net : Patch C S P) (useful : ∀ i ∈ C, Active (part b) i) :
    Near P [b] 30 := by
  intro z mz
  obtain ⟨a,ma,localZ⟩ := NearBlocks.ink_cloud.mp mz
  obtain ⟨w,rfl,mw⟩ := net.control _ ma
  obtain ⟨i,mi,cost⟩ := step_gap mw localZ
  obtain ⟨v,mv,cellV⟩ := useful _ mi
  refine ⟨v,by rw [ink_one];exact mv,?_⟩
  linarith [dist_triangle z (centre i) v,dist_comm v (centre i),in_range cellV]

theorem Patch.cover {S : Finset Grid} (net : Patch C S P) (reach : part b ⊆ cloud C) :
    ∀ x ∈ part b, ∃ y ∈ S.image Switch.pt, dist x y ≤ 22 := by
  obtain ⟨⟨A,q⟩,_⟩ := net.plan.packet
  intro x hx
  obtain ⟨i,mi,cellX⟩ := in_cloud.mp (reach hx)
  exact ⟨_,q.tree.cover.member (net.includes _ mi) (origin_site _),in_range cellX⟩

theorem Patch.estimate {S : Finset Grid} (net : Patch C S P) (reach : part b ⊆ cloud C) :
    Near [b] P 30 := by
  obtain ⟨⟨A,q⟩,_⟩ := net.plan.packet
  intro z hz
  rw [ink_one] at hz
  obtain ⟨v,mv,d⟩ := net.cover reach z hz
  exact ⟨v,(compact q).2.2.1 mv,by linarith⟩

theorem network_gap {S : Finset Grid} (net : Patch C S P) (reach : part b ⊆ cloud C)
    (useful : ∀ i ∈ C, Active (part b) i) :
    Metric.hausdorffDist (ink [b]) (ink P) ≤ 30 :=
  Metric.hausdorffDist_le_of_mem_dist (by norm_num) (net.estimate reach) (net.close useful)

theorem mark_gap {S : Finset Grid} (net : Patch C S P) (reach : part b ⊆ cloud C) :
    b.scale/4-22 ≤ Metric.hausdorffDist (↑b.sites : Set Plane) (↑(S.image Switch.pt) : Set Plane) := by
  let p : Layout b.sites b.threshold [b] := .one b
  have center : b.place J₀ ∈ part b := (view0 b).base
  obtain ⟨v,mv,near⟩ := net.cover reach _ center
  have full : (↑b.sites : Set Plane).Nonempty :=
    ⟨_,site _ (show p₀ ∈ Model.six by simp [Model.six])⟩
  have more : (↑(S.image Switch.pt) : Set Plane).Nonempty := ⟨_,mv⟩
  have finite := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded full more
    b.sites.finite_toSet.isBounded (S.image Switch.pt).finite_toSet.isBounded
  by_contra! bad
  obtain ⟨u,mu,e⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
    (show v ∈ (↑(S.image Switch.pt) : Set Plane) from mv) bad finite
  have gap := NearBlocks.hub_apart p (show b ∈ [b] by simp) (view0 b).point (show u ∈ b.sites from mu)
  linarith [dist_triangle (b.place J₀) v u,dist_comm v u]

end Oct.GridProof
#print axioms Oct.GridProof.network_gap
#print axioms Oct.GridProof.mark_gap
