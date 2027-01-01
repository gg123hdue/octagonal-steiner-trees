import OctFineModel
import OctFineCenters
import OctFineWire
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof.Fine
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


theorem near_center (h : box x i) : dist x ((atGrid (twice i)).place middle) ≤ 4 := by
  apply center_gap
  · simpa [twice] using h.1
  simpa [twice] using h.2

theorem network {S : Finset Grid} (net : Patch C S P) (reach : Shade C (part b))
    (live : ∀ a ∈ P, ∃ i, a=atGrid i ∧ active (part b) i) :
    hausdorffDist (ink [b]) (ink P) ≤ 5+u/2 := by
  have hu : 0 < u := by unfold u;linarith [r_lo]
  apply hausdorffDist_le_of_mem_dist (by linarith)
  · intro x hx
    rw [ink_one] at hx
    obtain ⟨i,mi,box⟩ := reach x hx
    exact ⟨_,NearBlocks.ink_cloud.mpr ⟨_,net.includes _ mi,center_ink _⟩,
      (near_center box).trans (by linarith)⟩
  intro x hx
  obtain ⟨a,ma,da⟩ := NearBlocks.ink_cloud.mp hx
  obtain ⟨i,rfl,y,my,e,f⟩ := live a ma
  refine ⟨y,by rw [ink_one];exact my,?_⟩
  linarith only [dist_triangle_right x y ((atGrid i).place middle),center_gap (i:=i) e f,radius i _ da]

theorem marks {S : Finset Grid} (net : Patch C S P) (reach : Shade C (part b)) :
    b.scale*((3*r-2)/4)-9/2 ≤ hausdorffDist (↑b.sites : Set Plane) (↑(S.image Switch.pt) : Set Plane) := by
  obtain ⟨⟨A,q⟩,_⟩ := net.plan.packet
  obtain ⟨z,mz,gap⟩ := fine_gap b
  obtain ⟨i,mi,box⟩ := reach z mz
  obtain ⟨v,mv,near⟩ := center_site (twice i)
  have siteV := q.tree.cover.member (net.includes _ mi) mv
  have full : (↑b.sites : Set Plane).Nonempty :=
    ⟨_,site _ (show p₀ ∈ Model.six by simp [Model.six])⟩
  have more : (↑(S.image Switch.pt) : Set Plane).Nonempty := ⟨_,siteV⟩
  have finite := hausdorffEDist_ne_top_of_nonempty_of_bounded full more
    b.sites.finite_toSet.isBounded (S.image Switch.pt).finite_toSet.isBounded
  by_contra! bad
  obtain ⟨w,mw,e⟩ := exists_dist_lt_of_hausdorffDist_lt'
    (show v ∈ (↑(S.image Switch.pt) : Set Plane) from siteV) bad finite
  linarith only [dist_triangle_right z v ((atGrid (twice i)).place middle),near_center box,near,
    dist_triangle z v w,gap w mw,e,dist_comm v w]

end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.network
#print axioms Oct.GridProof.Fine.marks
