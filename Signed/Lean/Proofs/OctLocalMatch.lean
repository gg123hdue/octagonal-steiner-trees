import OctLocalElbow
import OctLocalCosts
import OctCount
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

open Sector
variable {s t' : Finset Plane} {P Q : List Block}
  {a b c d a' b' : Block} {A B : Assembly.Matrix} {i j z : Plane}

open Oct.Proximity

theorem close_sites (q : Layout t' B Q) (lq : Room Q D) {v w : Plane}
    (hx : v ∈ t') (hy : w ∈ t') (gap : dist v w < 20*D) : v=w := by
  obtain ⟨a,ma,h⟩ := (q.tree.cover v).mp hx
  obtain ⟨z,e⟩ := short_set h
  have vx : Vertex Q v := ⟨(v,z),List.mem_flatMap.mpr ⟨a,ma,e⟩,.inl rfl⟩
  obtain ⟨b,mb,u,link,hit⟩ := ball_safe q vx lq ((compact q).2.2.1 hy) gap
  have mx := marks q mb hx link.here
  have my := marks q mb hy (by
    rcases link with j|j
    · exact ⟨(v,u),j,hit⟩
    exact ⟨(u,v),j,reverse hit⟩)
  by_contra ne
  linarith only [gap,lq _ mb,b.spacing _ mx _ my ne,dist_nonneg (x:=v) (y:=w)]

theorem strip_swap {v : V} (ha : a.opposite.place i = a.place j)
    (hb : b.opposite.place i = b.place j) (e : Strip a b j v D) :
    Strip a.opposite b.opposite i v D := by
  obtain ⟨n,e⟩ := e
  refine ⟨-n,?_⟩
  rw [ha,hb,show a.opposite.orient v = -a.orient v by rfl,neg_smul,smul_neg,neg_neg]
  exact e

theorem opposite_fit (e : Fit a b D) : Fit a.opposite b.opposite D := by
  refine ⟨funext (fun v => congrArg Neg.neg (congrFun e.orient v)),e.change,?_⟩
  intro i mi
  obtain ⟨j,mj,ha,hb⟩ : ∃ j ∈ Firm.nodes, a.opposite.place i = a.place j ∧
      b.opposite.place i = b.place j := by
    simp only [Firm.nodes,mem_insert,mem_singleton] at mi
    rcases mi with rfl|rfl|rfl|rfl
    · exact ⟨J₃,by simp [Firm.nodes],a.opp_J0,b.opp_J0⟩
    · exact ⟨J₂,by simp [Firm.nodes],a.opp_J1,b.opp_J1⟩
    · exact ⟨J₁,by simp [Firm.nodes],a.opp_J2,b.opp_J2⟩
    · exact ⟨J₀,by simp [Firm.nodes],a.opp_J3,b.opp_J3⟩
  obtain ⟨h,h1,h2,h3⟩ := e.junctions j mj
  exact ⟨by rw [ha,hb];exact h,strip_swap ha hb h1,strip_swap ha hb h2,strip_swap ha hb h3⟩

structure MatchOn (P : List Block) (a c : Block) (D : ℝ) : Prop where
  fit : Fit a c D
  cost : ∀ i ∈ Model.six, Leaf P (a.place i) → dist (a.place i) (c.place i) ≤ D

theorem MatchOn.swap (e : MatchOn P a c D) : MatchOn P a.opposite c.opposite D := by
  refine ⟨opposite_fit e.fit,?_⟩
  intro i mi
  simp only [Model.six,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [a.opp_p0,c.opp_p0];exact e.cost _ (by simp [Model.six])
  · rw [a.opp_p1,c.opp_p1];exact e.cost _ (by simp [Model.six])
  · rw [a.opp_p2,c.opp_p2];exact e.cost _ (by simp [Model.six])
  · rw [a.opp_p3,c.opp_p3];exact e.cost _ (by simp [Model.six])
  · rw [a.opp_p4,c.opp_p4];exact e.cost _ (by simp [Model.six])
  · rw [a.opp_p5,c.opp_p5];exact e.cost _ (by simp [Model.six])

theorem get_match (p : Layout s A P) (q : Layout t' B Q) (hd : 0<D)
    (pq : Near P Q D) (qp : Near Q P D) (lp : Room P D) (lq : Room Q D)
    (ma : a ∈ P) (ha : a'=a ∨ a'=a.opposite) :
    ∃ b ∈ Q, ∃ c : Block, c.sites=b.sites ∧ MatchOn P a' c D := by
  obtain ⟨b,mb,c,side,fit⟩ := match_block p q hd pq qp lp lq ma
  have same : c.sites=b.sites := side.elim (fun k => k ▸ rfl) (fun k => k.symm ▸ b.opposite_sites)
  have e : MatchOn P a c D := ⟨fit,fun _ mi => fit.leaf_left p q hd pq qp lp lq ma mb same mi⟩
  rcases ha with rfl|rfl
  · exact ⟨_,mb,c,same,e⟩
  exact ⟨_,mb,c.opposite,c.opposite_sites.trans same,e.swap⟩

end Oct.LocalBound
