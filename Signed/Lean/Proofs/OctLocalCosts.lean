import OctLocalRays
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

theorem price_end15 (h : Cage x y t D)
    (v2 : Four (shift x y t p₂) D)
    (v1 : Four (shift x y t p₁) D)
    (v5 : Four (shift x y t p₅) D) :
    N (shift x y t p₀) ≤ cap 1*D := by
  apply four.mpr
  constructor
  · refine combine ((2-r)/2) ((r)/2) (0)
      v1.e0 v2.e0 h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((2-r)/2) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((r)/2) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine (1) (0) (0)
      v1.e1 h.j0.e0 h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (1) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((1)/4) (1) ((1)/4)
      (flip v1.e3) v2.e2 v5.e3 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((1)/4) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (1) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((4+r)/4) ((r)/4) (0)
      v1.e3 (flip v5.e3) h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((4+r)/4) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((r)/4) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

theorem price_end25 (h : Cage x y t D)
    (v2 : Four (shift x y t p₂) D)
    (v5 : Four (shift x y t p₅) D) :
    N (shift x y t p₀) ≤ cap 2*D := by
  apply four.mpr
  constructor
  · refine combine ((2-r)/2) ((r)/2) (0)
      v2.e0 v5.e0 h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((2-r)/2) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((r)/2) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((4-2*r)/3) ((8-4*r)/3) ((-1+r)/3)
      h.j0.e0 h.j0.e2 v5.e2 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((4-2*r)/3) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((8-4*r)/3) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-1+r)/3) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-10+8*r)/7) ((2+4*r)/7) ((3-r)/7)
      (flip h.j0.e2) v2.e2 v5.e3 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-10+8*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((2+4*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((3-r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-24+22*r)/7) ((-12+11*r)/7) ((3-r)/7)
      h.j0.e2 (flip v2.e2) (flip v5.e3) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-24+22*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-12+11*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((3-r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

theorem price_end24 (h : Cage x y t D)
    (v2 : Four (shift x y t p₂) D)
    (v4 : Four (shift x y t p₄) D) :
    N (shift x y t p₀) ≤ cap 2*D := by
  apply four.mpr
  constructor
  · refine combine (-4+3*r) (-4+3*r) (2-r)
      h.j0.e0 h.j3.e1 v2.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (-4+3*r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((10-6*r)/3) ((8-4*r)/3) ((-1+r)/3)
      h.j0.e0 h.j0.e2 (flip v4.e3) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((10-6*r)/3) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((8-4*r)/3) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-1+r)/3) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-2+4*r)/7) ((4-r)/7) ((3+r)/7)
      (flip h.j0.e2) v2.e2 v4.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-2+4*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((4-r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((3+r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-8+12*r)/7) ((11-6*r)/7) ((8-5*r)/7)
      h.j0.e2 (flip v4.e0) (flip v4.e1) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-8+12*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((11-6*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((8-5*r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

theorem price_end21 (h : Cage x y t D)
    (v2 : Four (shift x y t p₂) D)
    (v1 : Four (shift x y t p₁) D) :
    N (shift x y t p₀) ≤ cap 3*D := by
  apply four.mpr
  constructor
  · refine combine ((2-r)/2) ((r)/2) (0)
      v1.e0 v2.e0 h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((2-r)/2) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((r)/2) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine (1) (0) (0)
      v1.e1 h.j0.e0 h.j0.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (1) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (0) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-8+14*r)/41) ((3+5*r)/41) ((48-2*r)/41)
      h.j3.e2 (flip v1.e1) v2.e2 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-8+14*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((3+5*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((48-2*r)/41) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((14-4*r)/41) ((5+22*r)/41) ((-2+24*r)/41)
      (flip h.j3.e2) v1.e1 (flip v2.e2) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((14-4*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((5+22*r)/41) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-2+24*r)/41) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

theorem price_free (h : Cage x y t D)
    (v2 : Four (shift x y t p₂) D) :
    N (shift x y t p₀) ≤ cap 4*D := by
  apply four.mpr
  constructor
  · refine combine (-4+3*r) (-4+3*r) (2-r)
      h.j0.e0 h.j3.e1 v2.e0 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (-4+3*r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine (2-r) ((22-12*r)/7) ((8-5*r)/7)
      h.j0.e0 h.j0.e2 (flip h.j3.e2) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ (2-r) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((22-12*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((8-5*r)/7) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-2+3*r)/7) ((-2+3*r)/7) (1)
      (flip h.j0.e2) h.j3.e2 v2.e2 h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-2+3*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (1) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert
  · refine combine ((-16+17*r)/7) ((-2+3*r)/7) (-1+r)
      h.j0.e2 (flip h.j3.e2) (flip v2.e2) h.hd ?_ ?_
    · rw [abs_of_nonneg (show (0:ℝ) ≤ ((-16+17*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ ((-2+3*r)/7) by linarith only [rL,rH]),
        abs_of_nonneg (show (0:ℝ) ≤ (-1+r) by linarith only [rL,rH])]
      simp only [cap,u];linarith only [rL,rH]
    · cert

end Oct.LocalBound
