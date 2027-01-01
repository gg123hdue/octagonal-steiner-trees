import OctProximitySharpLocal
import OctProximitySpan
/-! A tube estimate on parallel rods. At a junction the witness for
the first point can lie on any one of its incident rods. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane} {n m : ℝ}


def Witness (Y : Set Plane) (D : ℝ) (x y : Plane) :=
  ∃ z, Plane.chords.join y z ⊆ Y ∧ dist x z ≤ D

def Covered (Y : Set Plane) (D : ℝ) (x : Plane) :=
  ∃ z ∈ Y, dist x z ≤ D

theorem Witness.self {Y : Set Plane} (hy : y ∈ Y) (close : dist x y ≤ D) :
    Witness Y D x y := by
  refine ⟨y,?_,close⟩
  rintro _ ⟨v,_,rfl⟩
  simpa [Plane.segmentMap] using hy

theorem convex_pair (x y z w : Plane) (near : dist x y ≤ D) (far : dist z w ≤ D)
    (t0 : 0 ≤ k) (t1 : k ≤ 1) :
    dist (Plane.segmentMap x z k) (Plane.segmentMap y w k) ≤ D := by
  rw [Plane.dist_def]
  rw [show (Plane.segmentMap x z k).pt-(Plane.segmentMap y w k).pt =
    (1-k) • (x.pt-y.pt)+k • (z.pt-w.pt) by simp only [Plane.segmentMap];module]
  refine (N_add_le _ _).trans ?_
  rw [N_smul,N_smul,abs_of_nonneg (sub_nonneg.mpr t1),abs_of_nonneg t0]
  rw [Plane.dist_def] at near far
  linarith only [mul_le_mul_of_nonneg_left near (sub_nonneg.mpr t1),mul_le_mul_of_nonneg_left far t0]

theorem cap_ray {Y : Set Plane} (tip : Witness Y D x y)
    (mid : dist (go x d l) y ≤ D) (hl : 0<l) (hk : 0≤k) (le : k≤l) :
    Covered Y D (go x d k) := by
  obtain ⟨w,rod,w0⟩ := tip
  obtain ⟨i,⟨t0,t1⟩,e⟩ := go_join x d hl hk le
  refine ⟨_,rod (show _ ∈ Plane.chords.join y w from
    ⟨1-i,⟨by linarith,by linarith⟩,rfl⟩),?_⟩
  have eq : Plane.segmentMap y w (1-i)=Plane.segmentMap w y i := by
    apply Plane.ext;simp only [Plane.segmentMap];module
  rw [eq,← e]
  exact convex_pair x w _ y w0 mid t0 t1

theorem half_rod {Y : Set Plane} (tip : Witness Y D x y)
    (matchRod : Plane.chords.join y (go y d l) ⊆ Y) (hl : 0<l)
    (k0 : 0 ≤ k) (k1 : k+n ≤ l) (transverse : dist x (go y d n) ≤ D) :
    Covered Y D (go x d k) := by
  rcases le_or_gt 0 (k+n) with inside|before
  · refine ⟨_,matchRod (go_join _ _ hl inside k1),?_⟩
    rw [add_comm k]
    have aligned := nearby_advance x y d 0 n k
    rw [zero_add,show go x d 0=x by simp [go]] at aligned
    exact aligned.trans_le transverse
  apply cap_ray tip (l:=-n) _ (by linarith) k0 (by linarith)
  have dep := nearby_advance x y d 0 n (-n)
  rw [zero_add,add_neg_cancel,show go x d 0=x by simp [go],show go y d 0=y by simp [go]] at dep
  rw [dep]
  exact transverse

theorem rod_control {Y : Set Plane} {x' y' : Plane} (l0 : 0 < l)
    (a : x'=go x d k) (b : y'=go y d l) (kk : 0<k)
    (tip : Witness Y D x y) (endpt : Witness Y D x' y')
    (rod : Plane.chords.join y y' ⊆ Y)
    (low : ∃ n, dist x (go y d n) ≤ D ∧ k/2+n ≤ l)
    (high : ∃ n, dist x' (go y' (-d) n) ≤ D ∧ k/2+n ≤ l)
    (hit : z ∈ Plane.chords.join x x') : Covered Y D z := by
  subst x' y'
  obtain ⟨i,lo,hi,rfl⟩ := inside_ray hit kk
  rcases le_total i (k/2) with e|e
  · obtain ⟨n,near,small⟩ := low
    exact half_rod tip rod l0 lo (by linarith) near
  obtain ⟨n,near,small⟩ := high
  have rev : Plane.chords.join (go y d l) (go (go y d l) (-d) l) ⊆ Y := by
    rw [go_back];exact fun _ m => rod (reverse m)
  rw [← go_rev x d k i]
  exact half_rod endpt rev l0 (by linarith) (by linarith) near

end Oct.Example
#print axioms Oct.Example.rod_control
