import OctFirmMatch
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}

/-- Sharp coefficients, indexed by the smaller of the two block degrees. -/
def cap : ℕ → ℝ
  | 0 => 1
  | 1 => 1+u
  | 2 => (11+r)/7
  | 3 => (17+42*r)/41
  | _ => (27*r-25)/7

theorem rL : (1414213:ℝ)/1000000 < r := by nlinarith only [r_sq,r_nn]
theorem rH : r < (1414214:ℝ)/1000000 := by nlinarith only [r_sq]

theorem monotone_cap : Monotone cap := by
  apply monotone_nat_of_le_succ
  intro k
  match k with
  | 0 | 1 | 2 | 3 => simp [cap,u] <;> linarith only [rL,rH]
  | _ + 4 => exact le_rfl

theorem one_cap (k : ℕ) : 1 ≤ cap k := monotone_cap (Nat.zero_le k)

def shift (x y t : ℝ) (i : Plane) : V := (x,y)+t • i.pt

structure Four (w : V) (D : ℝ) : Prop where
  e0 : |w.1+q*w.2| ≤ D
  e1 : |w.1-q*w.2| ≤ D
  e2 : |q*w.1+w.2| ≤ D
  e3 : |q*w.1-w.2| ≤ D

theorem signs (a b : ℝ) : max |a+b| |a-b| = |a|+|b| := by
  have i := abs_add_le a b
  have j := abs_sub a b
  apply le_antisymm (max_le i j)
  rcases le_total 0 a with h|h <;> rcases le_total 0 b with k|k
  · rw [abs_of_nonneg h,abs_of_nonneg k]
    exact (le_abs_self _).trans (le_max_left _ _)
  · rw [abs_of_nonneg h,abs_of_nonpos k,← sub_eq_add_neg]
    exact (le_abs_self _).trans (le_max_right _ _)
  · rw [abs_of_nonpos h,abs_of_nonneg k,show -a+b = -(a-b) by ring]
    exact (neg_le_abs _).trans (le_max_right _ _)
  · rw [abs_of_nonpos h,abs_of_nonpos k,show -a+ -b = -(a+b) by ring]
    exact (neg_le_abs _).trans (le_max_left _ _)

theorem four {w : V} : N w ≤ D ↔ Four w D := by
  rw [N_as_max,← abs_of_nonneg q_nn,← abs_mul,← abs_mul,← signs,← signs,
    max_le_iff,max_le_iff,max_le_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,fun h => ⟨⟨h.e0,h.e1⟩,h.e2,h.e3⟩⟩

structure Three (w : V) (D : ℝ) : Prop where
  e0 : |w.1| ≤ D
  e1 : |u*w.1+u*w.2| ≤ D
  e2 : |u*w.1-u*w.2| ≤ D

theorem three {w : V} (h : |w.1| ≤ D ∧ |w.1|+|w.2| ≤ r*D) : Three w D := by
  have le : max |u*w.1+u*w.2| |u*w.1-u*w.2| ≤ D := by
    rw [signs,abs_mul,abs_mul,abs_of_pos u_pos,← mul_add]
    apply (mul_le_mul_of_nonneg_left h.2 u_pos.le).trans
    rw [← mul_assoc,show u*r=1 by unfold u;linarith only [r_sq],one_mul]
  exact ⟨h.1,(max_le_iff.mp le).1,(max_le_iff.mp le).2⟩

structure Cage (x y t D : ℝ) : Prop where
  hd : 0 ≤ D
  j0 : Three (shift x y t J₀) D
  j3 : Three (shift x y t J₃) D

def Stop (x y t D : ℝ) := |x-(3+5*r)/4*t| ≤ D

theorem combine {w e f g : ℝ} (a b c : ℝ)
    (he : |e| ≤ D) (hf : |f| ≤ D) (hg : |g| ≤ D) (hd : 0 ≤ D)
    (cost : |a|+|b|+|c| ≤ M) (eq : w = a*e+b*f+c*g) : |w| ≤ M*D := by
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul]
  have h := mul_le_mul_of_nonneg_right cost hd
  linarith only [h,mul_le_mul_of_nonneg_left he (abs_nonneg a),
    mul_le_mul_of_nonneg_left hf (abs_nonneg b),
    mul_le_mul_of_nonneg_left hg (abs_nonneg c)]

end Oct.LocalBound
