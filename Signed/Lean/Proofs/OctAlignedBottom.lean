import OctLocalOptimal
set_option autoImplicit false
set_option maxHeartbeats 550000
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

/-- A simultaneous comparison of the six model names. -/
def Aligned (a b : Block) (M : ℝ) :=
  ∀ v ∈ Model.six, dist (a.place v) (b.place v) ≤ M

theorem align_swap (e : Aligned a b M) : Aligned a.opposite b.opposite M := by
  intro i mi
  simp only [Model.six,mem_insert,mem_singleton] at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [a.opp_p0,b.opp_p0];exact e _ (by simp [Model.six])
  · rw [a.opp_p1,b.opp_p1];exact e _ (by simp [Model.six])
  · rw [a.opp_p2,b.opp_p2];exact e _ (by simp [Model.six])
  · rw [a.opp_p3,b.opp_p3];exact e _ (by simp [Model.six])
  · rw [a.opp_p4,b.opp_p4];exact e _ (by simp [Model.six])
  · rw [a.opp_p5,b.opp_p5];exact e _ (by simp [Model.six])

theorem mapped (a : Block) (i j : Plane) (t : ℝ) :
    a.place (Plane.segmentMap i j t) = Plane.segmentMap (a.place i) (a.place j) t := by
  apply Plane.ext
  simp only [Block.place,Plane.segmentMap,a.symmetry.add_eq,a.symmetry.sub,a.symmetry.scalar]
  module

theorem mix_point {h : ℝ} (di : dist (a.place i) (b.place i) ≤ M)
    (dj : dist (a.place j) (b.place j) ≤ M) (lo : 0 ≤ h) (hi : h ≤ 1) :
    dist (a.place (Plane.segmentMap i j h)) (b.place (Plane.segmentMap i j h)) ≤ M := by
  rw [mapped,mapped]
  exact Example.convex_pair _ _ _ _ di dj lo hi

theorem hub_coordinates :
    J₀=Plane.segmentMap p₀ (Plane.segmentMap p₁ p₄ ((3-r)/7)) (1/2) ∧
    J₁=Plane.segmentMap p₀ (Plane.segmentMap p₁ p₄ ((11+r)/21)) (3/4) := by
  constructor <;> apply Plane.ext <;> ext <;>
    simp [p₀,p₁,p₄,J₀,J₁,Model.b,Model.c,Model.w,Plane.segmentMap] <;> nlinarith only [r_sq]

theorem Aligned.bottom (e : Aligned a b M) :
    dist (a.place J₀) (b.place J₀) ≤ M ∧ dist (a.place J₁) (b.place J₁) ≤ M := by
  have hull {t : ℝ} (p : 0≤t) (q : t≤1) := mix_point
    (e p₁ (by simp [Model.six])) (e p₄ (by simp [Model.six])) p q
  have h := e p₀ (by simp [Model.six])
  constructor
  · rw [hub_coordinates.1]
    exact mix_point h (hull (by linarith [rL,rH]) (by linarith [rL,rH])) (by norm_num) (by norm_num)
  rw [hub_coordinates.2]
  exact mix_point h (hull (by linarith [rL,rH]) (by linarith [rL,rH])) (by norm_num) (by norm_num)

end Oct.LocalBound
