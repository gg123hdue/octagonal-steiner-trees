import OctSoloGlobal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

open Oct.LocalBound Metric

variable {s t : Finset Plane} {a b : Block} {D : ℝ}

theorem strict_cover (pos : 0 < D)
    (small : ∀ x ∈ s, ∃ y ∈ t, dist x y < D) :
    ∃ r : ℝ, 0 ≤ r ∧ r < D ∧ ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,pos,by simp⟩
  | @insert a u _ ih =>
    obtain ⟨r,nn,lt,m⟩ := ih (fun x h => small x (Finset.mem_insert_of_mem h))
    obtain ⟨b,hb,ab⟩ := small a (Finset.mem_insert_self _ _)
    refine ⟨max r (dist a b),le_max_of_le_left nn,max_lt lt ab,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hu
    · exact ⟨_,hb,le_max_right _ _⟩
    obtain ⟨y,hy,h⟩ := m _ hu
    exact ⟨y,hy,h.trans (le_max_left _ _)⟩

def Stayed (s t : Finset Plane) (D : ℝ) :=
  ∃ x ∈ s, ∀ y ∈ t, D ≤ dist x y

theorem has_far (pos : 0 < D) (h : D ≤ hd s t) :
    Stayed s t D ∨ Stayed t s D := by
  by_contra! bad
  obtain ⟨ab,ba⟩ := bad
  unfold Stayed at ab ba
  push Not at ab ba
  obtain ⟨d,d0,dlt,a⟩ := strict_cover pos ab
  obtain ⟨e,_,elt,b⟩ := strict_cover pos ba
  have near : hd s t ≤ max d e := by
    apply hausdorffDist_le_of_mem_dist (le_max_of_le_left d0)
    · intro x hx
      obtain ⟨y,hy,v⟩ := a x hx
      exact ⟨_,hy,v.trans (le_max_left _ _)⟩
    intro y hy
    obtain ⟨x,hx,v⟩ := b y hy
    exact ⟨_,hx,v.trans (le_max_right _ _)⟩
  exact (max_lt dlt elt).not_ge (h.trans near)

/-- The two index reversals preserve the unmarked network. -/
def Canonical (a b : Block) (D : ℝ) :=
  ∃ (z : Plane) (F : V → V) (u v : Bool), z ∈ a.sites ∧ Move F ∧
    (∀ j < 10, F ((node a u j).pt-z.pt) = (D/320) • readV (first j)) ∧
    (∀ j < 10, F ((node b v j).pt-z.pt) = (D/320) • readV (second j))

theorem corner_forced (pos : 0 < D)
    (ab : closeCorners a b D) (ba : closeCorners b a D)
    (eq : rho * D ≤ hd a.sites b.sites) :
    Canonical a b D ∨ Canonical b a D := by
  have make {a b : Block} (m : closeCorners a b D) (n : closeCorners b a D)
      (h : Stayed a.sites b.sites (rho*D)) : Canonical a b D := by
    obtain ⟨z,hz,far⟩ := h
    obtain ⟨F,u,v,mv,p,q⟩ := equality_sites hz pos m n far
    exact ⟨z,F,u,v,hz,mv,p,q⟩
  exact (has_far (mul_pos (zero_lt_one.trans_le rho_one) pos) eq).imp (make ab ba) (make ba ab)

theorem forced (a b : Block) (pos : 0 < hausdorffDist (part a) (part b))
    (eq : hd a.sites b.sites = rho*hausdorffDist (part a) (part b)) :
    Canonical a b (hausdorffDist (part a) (part b)) ∨
    Canonical b a (hausdorffDist (part a) (part b)) :=
  corner_forced pos (drawn a b) (by rw [hausdorffDist_comm]; exact drawn b a) eq.ge

end Oct.One
#print axioms Oct.One.forced
