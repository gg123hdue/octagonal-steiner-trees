import OctFirmMatch

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Firm
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane}

def Leaf (P : List Block) (x : Plane) : Prop :=
  ∀ a ∈ P, x ∈ a.sites → ∀ b ∈ P, x ∈ b.sites → a=b

theorem original_arm (h : i ∈ Model.six) :
    ∃ j, (i,j) ∈ Model.arms := by
  simp only [Model.six,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨J₀,by simp [Model.arms]⟩
  · exact ⟨J₀,by simp [Model.arms]⟩
  · exact ⟨J₁,by simp [Model.arms]⟩
  · exact ⟨J₂,by simp [Model.arms]⟩
  · exact ⟨J₃,by simp [Model.arms]⟩
  exact ⟨J₃,by simp [Model.arms]⟩


theorem clipped (q : Layout t B Q) (lq : Room Q D) (mb : b ∈ Q)
    {c : Block} (same : c.sites=b.sites) (hi : i ∈ Model.six) (arm : (i,j) ∈ Model.arms)
    (leaf : Leaf Q (c.place i)) (hz : z ∈ ink Q) (near : dist (c.place i) z < 20*D) :
    ∃ n : ℝ, 0 ≤ n ∧ z=go (c.place i) (c.orient (j.pt-i.pt)) n := by
  have mark : c.place i ∈ b.sites := by rw [← same];exact site _ hi
  have edge : Link b (c.place i) (c.place j) := by
    let e := (c.place i,c.place j)
    have h : e ∈ c.rods := copy_edge c arm
    have test := (Block.rods_eq_of_sites c b same).mem_iff.mp
      (List.mem_map.mpr ⟨e,h,rfl⟩ : Bridge.segment e ∈ c.rods.map Bridge.segment)
    obtain ⟨u,hu,hu'⟩ := List.mem_map.mp test
    rcases (Bridge.segment_iff _ _).mp hu' with rfl|rfl
    · exact .inl hu
    exact .inr hu
  obtain ⟨e,me,_,ends⟩ := edge.member mb
  have at0 : Vertex Q (c.place i) := ⟨_,me,ends.imp (fun h => h.1.symm) (fun h => h.2.symm)⟩
  obtain ⟨a,ma,u,arm0,m⟩ := ball_safe q at0 lq hz near
  obtain rfl := leaf b mb mark a ma (marks q ma (q.tree.cover.member mb mark) arm0.here)
  rw [only_tip mark arm0 edge] at m
  obtain ⟨n,⟨lo,_⟩,rfl⟩ := m
  refine ⟨n*c.scale,mul_nonneg lo c.pos.le,?_⟩
  apply Plane.ext
  simp only [Plane.segmentMap,go,Block.place,c.symmetry.sub,smul_sub,mul_smul]
  module

theorem ray_nearest (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (lq : Room Q D) (ma : a ∈ P) (mb : b ∈ Q) {c : Block}
    (same : c.sites=b.sites) (hi : i ∈ Model.six) (arm : (i,j) ∈ Model.arms)
    (leaf : Leaf Q (c.place i)) (near : dist (a.place i) (c.place i) ≤ 3*D) :
    ∃ n : ℝ, 0 ≤ n ∧ dist (a.place i) (go (c.place i) (c.orient (j.pt-i.pt)) n) ≤ D := by
  obtain ⟨z,hz,m⟩ := pq _ ((compact p).2.2.1 (p.tree.cover.member ma (site a hi)))
  have h : dist (c.place i) z < 20*D := by
    linarith [dist_triangle (c.place i) (a.place i) z,dist_comm (c.place i) (a.place i)]
  obtain ⟨n,u,rfl⟩ := clipped q lq mb same hi arm leaf hz h
  exact ⟨_,u,m⟩

theorem same_tip (pos : 0 ≤ k) (pos' : 0 ≤ l)
    (one : dist x (go y d k) ≤ D) (two : dist y (go x d l) ≤ D) : dist x y ≤ D := by
  obtain ⟨f,hf,e⟩ := norming (x.pt-y.pt)
  rw [dist_comm] at two
  rw [Plane.dist_def] at one two ⊢
  rcases le_total 0 (dot f d) with s|s
  · have a := (hf _).trans two
    rw [show (go x d l).pt-y.pt=x.pt-y.pt+l • d by simp [go];abel,dot_add,
      show dot f (l • d)=l*dot f d by simp [dot];ring,e] at a
    exact le_trans (le_add_of_nonneg_right (mul_nonneg pos' s)) a
  have a := (hf _).trans one
  rw [show x.pt-(go y d k).pt=x.pt-y.pt-k • d by simp [go];abel,dot_sub,
    show dot f (k • d)=k*dot f d by simp [dot];ring,e] at a
  linarith only [a,mul_nonpos_of_nonneg_of_nonpos pos s]

theorem Fit.leaf (p : Layout s A P) (q : Layout t B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (mb : b ∈ Q) {c : Block} (same : c.sites=b.sites)
    (e : Fit a c D) (hi : i ∈ Model.six) (left : Leaf P (a.place i)) (right : Leaf Q (c.place i)) :
    dist (a.place i) (c.place i) ≤ D := by
  obtain ⟨j,arm⟩ := original_arm hi
  obtain ⟨m,hm,test⟩ := ray_nearest p q hd pq lq ma mb same hi arm right (e.ends _ hi)
  have mark : c.place i ∈ b.sites := by rw [← same];exact site _ hi
  obtain ⟨z,hz,r0⟩ := qp _ ((compact q).2.2.1 (q.tree.cover.member mb mark))
  obtain ⟨n,hn,rfl⟩ := clipped p lp ma rfl hi arm left hz (by
    linarith [e.ends i hi,dist_triangle (a.place i) (c.place i) z])
  rw [e.orient] at test
  exact same_tip hm hn test r0

end Oct.Firm
#print axioms Oct.Firm.Fit.leaf
