import OctProximityInterior
import OctNearBlocks
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Oct.NearBlocks
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
variable {s t l r' : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {D R : ℝ}

open Oct.Proximity
local notation "V" => ℝ × ℝ
variable {S k l m i : ℝ} {d f g : V} {w z' : Plane}

/-- A marked vertex cannot occur in the open middle of a rod. -/
theorem site_vertex (p : Layout s A P) (hz : z ∈ s) : Vertex P z := by
  obtain ⟨b,mb,hb⟩ := (p.tree.cover z).mp hz
  obtain ⟨x,edge⟩ := short_set hb
  exact ⟨(z,x), List.mem_flatMap.mpr ⟨b,mb,edge⟩, .inl rfl⟩

theorem near_end (p : Layout s A P) (hz : z ∈ s)
    (e : Shot P x d l) (nd : N d=1) (hl : 0 < l) (hk : 0 ≤ k) (le : k ≤ l)
    (close : dist (go x d k) z ≤ D) : dist x z ≤ 2*D ∨ dist (go x d l) z ≤ 2*D := by
  by_cases early : k ≤ D
  · left
    linarith only [early,close,dist_triangle_left x z (go x d k),go_dist x nd hk]
  by_cases late : l-k ≤ D
  · right
    have gap := go_gap x nd k l
    rw [abs_of_nonpos (sub_nonpos.mpr le)] at gap
    linarith only [gap,close,late,dist_triangle_left (go x d l) z (go x d k)]
  have hit := interior p e nd hl hk le ((compact p).2.2.1 hz)
    (close.trans_lt (lt_of_not_ge early)) (close.trans_lt (lt_of_not_ge late))
  obtain ⟨_,ma,edge⟩ := e
  obtain ⟨j,mj,eq,ends⟩ := edge.member ma
  rw [eq] at hit
  have pos := (show 0 ≤ dist (go x d k) z from dist_nonneg).trans close
  have h := (site_vertex p hz).endpoint p mj hit
  have alt : z=x ∨ z=go x d l := by rcases ends with ⟨a,b⟩|⟨a,b⟩ <;> grind
  rcases alt with rfl|rfl
  · left; rw [dist_self]; linarith
  right; rw [dist_self]; linarith

theorem hub_apart (p : Layout s A P) (mb : b ∈ P) (h : hub b y) (hz : z ∈ s) :
    b.scale/4 ≤ dist y z := by
  have j : Hub P y := ⟨b,mb,h⟩
  obtain ⟨_,_,_,_,frame⟩ := h.frame
  exact node_bound p mb frame (site_vertex p hz) (fun eq => j.not_site p (eq.symm ▸ hz))

theorem near_site (p : Layout s A P) (mb : b ∈ P) (h : hub b y) (hz : z ∈ s)
    (e : Link b y (go y d l)) (nd : N d=1) (hl : 0 < l) (hk : 0 ≤ k) (le : k ≤ l)
    (close : dist (go y d k) z ≤ D) (big : 8*D < b.scale) :
    go y d l ∈ b.sites ∧ dist (go y d l) z ≤ 2*D := by
  rcases near_end p hz ⟨b,mb,e⟩ nd hl hk le close with early|late
  · linarith only [big,early,hub_apart p mb h hz]
  refine ⟨?_,late⟩
  rcases edges_at (x:=go y d l) (y:=y) (a:=b) (Or.symm e) with j|k'
  · linarith only [big,late,hub_apart p mb j hz]
  exact k'.1

end Oct.NearBlocks
#print axioms Oct.NearBlocks.near_site
