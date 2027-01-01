import OctSoloPlace
import OctSoloBound

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

variable {F : V → V} {g i j : ℕ} {x z : Plane} {a b : Block} {e l : Bool}
  {D : ℝ} {p : Config}

def closeCorners (a b : Block) (D : ℝ) :=
  ∀ j ∈ corners, ∃ w ∈ part b, dist (a.place (fid j)) w ≤ D

theorem node_tip (a : Block) (l : Bool) {j : ℕ} (hj : j∈tips) : node a l j ∈ a.sites :=
  Finset.mem_image.mpr ⟨fid (index l j),(coded_tip _).mpr ⟨_,tip_index l j hj,rfl⟩,rfl⟩

theorem actual_rods (m : Move F) (z : Plane) (b₀ : Bool)
    (act1 : ∀ j < 10, atPt g i p b₀ j = rel F z (node a e j))
    (act2 : ∀ j < 10, atPt g i p (!b₀) j = rel F z (node b l j))
    (test : closeCorners a b (5*p.d)) (hj : j∈corners) :
    ∃ k ∈ init (.hit b₀ j), ∀ n, n<16 →
      ∃ u ∈ ends k, see n (atPt g i p b₀ j - atPt g i p (!b₀) u) ≤ 10*p.d := by
  obtain ⟨w,hw,dw⟩ := test _ (corner_index e j hj)
  obtain ⟨k,hk,hs⟩ := targets m l hw z
  refine ⟨k,hk,?_⟩
  intro n hn
  obtain ⟨t,ht,h⟩ := hs n
  refine ⟨t,ht,?_⟩
  have jl : j<10 := by simp [corners] at hj;omega
  have h' := see_upper n hn (rel F z (node a e j)-rel F z w)
  rw [rel_cost m,see_sub] at h'
  rw [act1 j jl,act2 t (keyLt k hk t ht),see_sub]
  change dist (node a e j) w ≤ 5*p.d at dw
  change see n (rel F z w) ≤ see n (rel F z (node b l t)) at h
  linarith only [dw,h,h']

theorem Place_visible (a₀ : Placement a b z F e l g i p)
    (ab : closeCorners a b (5*p.d)) (ba : closeCorners b a (5*p.d)) : Visible g i p := by
  intro c j hj
  cases c
  · exact actual_rods a₀.rot z false a₀.first a₀.second ab hj
  exact actual_rods a₀.rot z true a₀.second a₀.first ba hj

theorem second_distance (pl : Placement a b z F e l g i p) (hj : j∈tips) :
    N (atPt g i p true j) = dist z (node b l j) := by
  have jl : j<10 := by simp [tips] at hj; omega
  rw [pl.second j jl,rel,pl.rot.norm,dist_comm,Plane.dist_def]

theorem at_corners (hz : z ∈ a.sites) (pos : 0 < D)
    (ab : closeCorners a b D) (ba : closeCorners b a D) :
    ∃ y ∈ b.sites, dist z y ≤ rho*D := by
  obtain ⟨F,u,v,g,i,p,h,hp,rfl⟩ := place_both a b hz pos
  obtain ⟨j,hj,le⟩ := finite_bound h.lg h.li hp (Place_visible h ab ba)
  exact ⟨_,node_tip b v hj,(second_distance h hj).symm.le.trans le⟩

/-- The distinguished site has canonical index 1 with relative orientation
5 (reflection about the 22.5-degree line).
All coordinates and the scale are then determined. -/
theorem equality_sites (hz : z ∈ a.sites) (pos : 0 < D)
    (ab : closeCorners a b D) (ba : closeCorners b a D)
    (far : ∀ y ∈ b.sites, rho*D ≤ dist z y) :
    ∃ (F : V → V) (u v : Bool), Move F ∧
      (∀ j < 10, F ((node a u j).pt-z.pt) = (D/320) • readV (first j)) ∧
      (∀ j < 10, F ((node b v j).pt-z.pt) = (D/320) • readV (second j)) := by
  obtain ⟨F,u,v,g,i,p,h,hp,rfl⟩ := place_both a b hz pos
  have bad : Distant g i p := by
    intro j hj
    rw [second_distance h hj]
    exact far _ (node_tip b v hj)
  have elt := equality_parameters h.lg h.li hp (Place_visible h ab ba) bad
  refine ⟨F,u,v,h.rot,?_,?_⟩
  · intro j hj
    change rel F z _ = _
    rw [← h.first j hj,rigid_first elt]
    ring_nf
  intro j hj
  change rel F z _ = _
  rw [← h.second j hj,rigid_second elt]
  ring_nf

end Oct.One
#print axioms Oct.One.at_corners
#print axioms Oct.One.equality_sites
