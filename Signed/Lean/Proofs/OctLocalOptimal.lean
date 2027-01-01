import OctLocalImages
import OctExample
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

variable {k n : ℕ} {X Y : Set Plane}

theorem eligible_of_layout (p : Layout s A P) (len : P.length ≤ k) : Eligible k s (ink P) := by
  have rank := p.incidence.rank
  exact .inr ⟨Images.two p,by omega,p.equality,(every_connected (Images.two p) p.equality).mpr ⟨_,_,p,rfl⟩⟩

/-- A local recovery problem expressed on the two unlabelled images. -/
structure Window (k : ℕ) (s t : Finset Plane) (X Y : Set Plane) : Prop where
  left : Eligible k s X
  right : Eligible k t Y
  xgap : Spaced s (Metric.hausdorffDist X Y)
  ygap : Spaced t (Metric.hausdorffDist X Y)

def Valid (k : ℕ) (M : ℝ) := ∀ {s t : Finset Plane} {X Y : Set Plane}, Window k s t X Y →
  Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ M*Metric.hausdorffDist X Y

theorem realizes (k : ℕ) :
    ∃ (s t : Finset Plane) (X Y : Set Plane), Window k s t X Y ∧ 0 < Metric.hausdorffDist X Y ∧
      Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane) =
        cap (k/2)*Metric.hausdorffDist X Y := by
  by_cases low : k/2=0
  · have space (v : Plane) (d : ℝ) : Spaced {v} d := by
      simp [Spaced]
    refine ⟨{p₀},{p₁},{p₀},{p₁},⟨.inl ⟨_,rfl,rfl⟩,.inl ⟨_,rfl,rfl⟩,space _ _,space _ _⟩,?_,?_⟩
    · rw [Metric.hausdorffDist_singleton,d01];norm_num
    simp [low,cap]
  let n := min (k/2) 4
  have h1 : 1 ≤ n := by dsimp [n];omega
  have h4 : n ≤ 4 := min_le_right _ _
  have cost : cap (k/2) = cap n := by
    by_cases b : k/2 ≤ 4
    · rw [show n = k/2 from min_eq_left b]
    have m : n = 4 := min_eq_right (by omega)
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k/2 by omega)
    rw [m,e,Nat.add_comm]
    rfl
  obtain ⟨s,t,A,B,P,Q,p,q,hp,hq,lp,lq,dist,marked⟩ := Example.attaining n h1 h4
  have small : 2*n ≤ k := by dsimp [n];omega
  refine ⟨s,t,ink P,ink Q,⟨eligible_of_layout p (by omega),eligible_of_layout q (by omega),?_,?_⟩,
    by rw [dist];exact Example.err_pos,by rw [cost,dist,marked]⟩
  · rw [dist];exact (intrinsic p.incidence).mp lp
  rw [dist];exact (intrinsic q.incidence).mp lq

/-- All five sharp constants, including attainment at positive distance. -/
theorem optimal (k : ℕ) : IsLeast {M : ℝ | Valid k M} (cap (k/2)) := by
  refine ⟨?_,?_⟩
  · intro s t X Y w
    exact local_images w.left w.right w.xgap w.ygap
  intro M hm
  obtain ⟨s,t,X,Y,w,pos,eq⟩ := realizes k
  exact le_of_mul_le_mul_right (eq.ge.trans ((show Valid k M from hm) w)) pos

end Oct.LocalBound
#print axioms Oct.LocalBound.realizes
#print axioms Oct.LocalBound.optimal
