import OctSoloOptimal
import OctSoloRigid

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.Fill.Loop Oct.LocalBound Metric Oct.GridProof.Fine

variable {a b : Block} {e l s : Bool} {x y z w u : Plane}
    {F : V → V} {D : ℝ} {i j : ℕ}

theorem index_twice (e : Bool) {i : ℕ} (h : i<10) : index e (index e i) = i := by
  unfold index
  split_ifs <;> omega

theorem in_rods (e : Bool) :
    ∀ d ∈ allRods, d.1<10 ∧ d.2<10 ∧
      ((index e d.1,index e d.2) ∈ allRods ∨ (index e d.2,index e d.1) ∈ allRods) := by
  cases e <;> decide +kernel

theorem into_rod (a : Block) (e : Bool) (h : (i,j) ∈ allRods) :
    Plane.chords.join (node a e i) (node a e j) ⊆ part a := by
  rcases (in_rods e _ h).2.2 with m|m
  · intro w hw
    refine ⟨(node a e i,node a e j),?_,hw⟩
    rw [coded_rods]
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  rw [flip_join]
  intro w hw
  refine ⟨(node a e j,node a e i),?_,hw⟩
  rw [coded_rods]
  exact List.mem_map.mpr ⟨_,m,rfl⟩

theorem from_rod (e : Bool) (h : x ∈ part a) :
    ∃ i j, (i,j) ∈ allRods ∧ x ∈ Plane.chords.join (node a e i) (node a e j) := by
  obtain ⟨d,hd,hx⟩ := h
  rw [coded_rods] at hd
  obtain ⟨⟨i,j⟩,hk,rfl⟩ := List.mem_map.mp hd
  obtain ⟨hi,hj,u⟩ := in_rods e _ hk
  have m : x ∈ Plane.chords.join (node a e (index e i)) (node a e (index e j)) := by
    rw [node,node,index_twice e (show i<10 from hi),index_twice e (show j<10 from hj)]
    exact hx
  rcases u with u|u
  · exact ⟨_,_,u,m⟩
  exact ⟨_,_,u,by rw [flip_join];exact m⟩

def carries (F : V → V) (z : Plane) (D : ℝ) (x y : Plane) :=
  rel F z x = (D/20) • y.pt

def aligned (F : V → V) (z : Plane) (D : ℝ) (a : Block) (e s : Bool) :=
  ∀ i < 10, carries F z D (node a e i) (node (model s) false i)

theorem scale_segment (m : Move F) (h : carries F z D x u) (h' : carries F z D y w)
    (t : ℝ) : carries F z D (Plane.segmentMap x y t) (Plane.segmentMap u w t) := by
  unfold carries rel at *
  simp only [Plane.segmentMap,m.sub,m.add_eq,m.scalar] at h h' ⊢
  rw [sub_eq_iff_eq_add.mp h,sub_eq_iff_eq_add.mp h']
  module

theorem scale_dist (m : Move F) (pos : 0 < D) (h : carries F z D x u)
    (h' : carries F z D y w) : dist x y = (D/20)*dist u w := by
  unfold carries at h h'
  rw [← rel_cost m z,h,h',← smul_sub,N_smul,abs_of_pos (by positivity),Plane.dist_def]

theorem aligned_down (m : Move F) (h : aligned F z D a e s) (hx : x ∈ part a) :
    ∃ u ∈ part (model s), carries F z D x u := by
  obtain ⟨i,j,ij,t,ht,rfl⟩ := from_rod e hx
  obtain ⟨hi,hj,_⟩ := in_rods e _ ij
  exact ⟨_,into_rod (model s) false ij ⟨t,ht,rfl⟩,scale_segment m (h _ hi) (h _ hj) t⟩

theorem aligned_up (m : Move F) (h : aligned F z D a e s) (hx : u ∈ part (model s)) :
    ∃ x ∈ part a, carries F z D x u := by
  obtain ⟨i,j,ij,t,ht,rfl⟩ := from_rod false hx
  obtain ⟨hi,hj,_⟩ := in_rods e _ ij
  exact ⟨_,into_rod a e ij ⟨t,ht,rfl⟩,scale_segment m (h _ hi) (h _ hj) t⟩

theorem near_model (m : Move F) (pos : 0 < D)
    (h : aligned F z D a e s) (h' : aligned F z D b l (!s)) (hx : x ∈ part a) :
    ∃ y ∈ part b, dist x y ≤ D := by
  obtain ⟨u,hu,xu⟩ := aligned_down m h hx
  obtain ⟨v,hv,uv⟩ := reach s hu
  obtain ⟨y,hy,yv⟩ := aligned_up m h' hv
  refine ⟨y,hy,?_⟩
  rw [scale_dist m pos xu yv]
  linarith only [mul_le_mul_of_nonneg_left uv pos.le]

end Oct.One
#print axioms Oct.One.near_model
