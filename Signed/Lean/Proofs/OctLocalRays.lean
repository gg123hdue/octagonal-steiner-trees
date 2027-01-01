import OctLocalCap
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Oct.LocalBound
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Model Oct.Firm
open scoped Classical
local notation "V" => ℝ × ℝ
variable {x y t D M : ℝ}


/- Each of the four dual lines is certified by at most three signed
   transverse or endpoint projections. All coefficients are exact. -/
private theorem flip {a : ℝ} (e : |a| ≤ D) : |-a| ≤ D := by rwa [abs_neg]
private theorem cube : r^3=2*r := by rw [pow_succ,r_sq]
private theorem quad : r^4=4 := by rw [show 4=2*2 by rfl,pow_mul,r_sq];norm_num

local macro "cert" : tactic => `(tactic|
  (simp only [shift,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Prod.fst_zero,Prod.snd_zero,p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,
    Model.b,Model.c,Model.w,u,q] <;> ring_nf <;> (try simp only [quad,cube,r_sq]) <;> ring))

theorem price_first (h : Cage x y t D) :
    N (shift x y t p₁) ≤ cap 1*D := by
  apply four.mpr
  constructor
  · refine combine (8-5*r) (6-4*r) (-4+3*r)
      h.j0.e0 h.j3.e1 (flip h.j3.e2) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (8-5*r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (6-4*r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (-4+3*r) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine (2-r) ((22-12*r)/7) ((8-5*r)/7)
      h.j0.e0 h.j0.e2 (flip h.j3.e2) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((22-12*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((8-5*r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-2+3*r)/7) (1) ((-5+4*r)/7)
      (flip h.j0.e2) h.j3.e1 (flip h.j3.e2) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-2+3*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (1) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-5+4*r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine (-1+r) ((-1+5*r)/7) ((8-5*r)/7)
      (flip h.j0.e1) h.j0.e2 h.j3.e2 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (-1+r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-1+5*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((8-5*r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

theorem price_short (h : Cage x y t D) :
    N (shift x y t p₂) ≤ cap 1*D := by
  apply four.mpr
  constructor
  · refine combine (2-r) (2-r) (0)
      h.j0.e1 h.j3.e0 h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((6-2*r)/7) (2-r) ((8-5*r)/7)
      h.j0.e2 h.j3.e0 h.j3.e2 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((6-2*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((8-5*r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine (1) (-1+r) (0)
      h.j0.e1 (flip h.j0.e2) h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (1) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (-1+r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine (-1+r) ((9-3*r)/7) ((-2+3*r)/7)
      (flip h.j0.e1) h.j0.e2 h.j3.e2 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (-1+r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((9-3*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-2+3*r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

theorem price_joint (h : Cage x y t D)
    (bar : Stop x y t D) :
    N (shift x y t p₀) ≤ cap 1*D := by
  apply four.mpr
  constructor
  · refine combine (10-7*r) (-8+6*r) (2-r)
      h.j0.e0 h.j3.e0 h.j3.e1 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (10-7*r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (-8+6*r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((108-57*r)/41) (2-r) ((26-16*r)/41)
      h.j0.e0 h.j0.e2 (flip bar) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((108-57*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((26-16*r)/41) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((31+3*r)/41) ((-31+38*r)/41) ((-6+10*r)/41)
      h.j0.e1 (flip h.j0.e2) bar h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((31+3*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-31+38*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-6+10*r)/41) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-51+44*r)/41) ((51-3*r)/41) ((-6+10*r)/41)
      (flip h.j0.e1) h.j0.e2 (flip bar) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-51+44*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((51-3*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-6+10*r)/41) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

end Oct.LocalBound
