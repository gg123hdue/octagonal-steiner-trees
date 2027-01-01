import OctWidthTube
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow.Width
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric


def BoundedSteps (s : Finset Plane) (D M : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Assembly.level s x y ≤ 9/2*D → dist x y ≤ M

variable {M : ℝ}

theorem walk_bound (cluster : BoundedSteps t D M) (pos : 0 < D)
    (nd : N d=1) (hlen : k < l)
    (hit : ∀ a : ℝ, k ≤ a → a ≤ l → ∃ y ∈ t, dist (go x d a) y ≤ 223/100*D) :
    l-k ≤ M + 446/100*D := by
  obtain ⟨n,gt⟩ := exists_nat_gt ((l-k)/(D/100))
  have hn : 0<(n:ℝ) := (div_pos (sub_pos.mpr hlen) (by linarith : 0 < D/100)).trans gt
  let e : ℝ := (l-k)/n
  have pe : 0 < e := div_pos (by linarith) hn
  have tiny : e < D/100 :=
    (div_lt_iff₀ hn).mpr ((div_lt_iff₀' (by linarith : 0 < D/100)).mp gt)
  have exactL : k+n*e=l := by unfold e;rw [mul_div_cancel₀ _ hn.ne'];ring
  let p (i : ℕ) := go x d (k+i*e)
  obtain ⟨y,my,first⟩ := hit k le_rfl hlen.le
  have travel (i : ℕ) (hi : i ≤ n) :
      ∃ z ∈ t, dist (p i) z ≤ 223/100*D ∧ Assembly.level t y z ≤ 9/2*D := by
    induction i with
    | zero =>
      refine ⟨y,my,by simpa [p] using first,?_⟩
      rw [(ultra t).self];linarith
    | succ i ih =>
      obtain ⟨w,mw,u,v⟩ := ih (by omega)
      have a := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):ℝ) ≤ n by exact_mod_cast hi) pe.le
      obtain ⟨z,mz,h⟩ := hit (k+((i+1:ℕ):ℝ)*e) (le_add_of_nonneg_right (by positivity))
        (by linarith only [a,exactL])
      change dist (p (i+1)) z ≤ _ at h
      refine ⟨z,mz,h,((ultra t).tri _ w _).trans (max_le v ((under mw mz).trans ?_))⟩
      have step : dist (p i) (p (i+1)) = e := by
        unfold p;rw [go_gap x nd,Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith)]
        ring
      linarith only [u,h,step,tiny,pos,dist_triangle (p i) (p (i+1)) z,
        dist_triangle w (p i) z,dist_comm w (p i)]
  obtain ⟨z,mz,h,c⟩ := travel n le_rfl
  unfold p at h
  rw [exactL] at h
  have span := dist_triangle (go x d k) y (go x d l)
  rw [go_gap x nd,abs_of_nonpos (by linarith : k-l≤0)] at span
  linarith only [span,cluster y my z mz c,first,h,dist_triangle_right y (go x d l) z]

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.walk_bound
