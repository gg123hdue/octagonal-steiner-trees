import OctSoloNormal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def rho : ℝ := (9:ℝ)/5 - r/2

theorem rho_one : 1 ≤ rho := by unfold rho; linarith [r_hi]
theorem rho_nn : 0 ≤ rho := zero_le_one.trans rho_one

def atPt (g i : ℕ) (p : Config) (b : Bool) (j : ℕ) : V :=
  if b then (p.x,p.y) + p.b • readV (cardPt g i true j)
  else p.a • readV (cardPt g i false j)

def Visible (g i : ℕ) (p : Config) :=
  ∀ b, ∀ j ∈ corners, ∃ k ∈ init (.hit b j), ∀ n, n<16 →
    ∃ u ∈ ends k, see n (atPt g i p b j - atPt g i p (!b) u) ≤ 10*p.d

def Distant (g i : ℕ) (p : Config) :=
  ∀ j ∈ tips, rho * (5*p.d) ≤ N (atPt g i p true j)

variable {g i : ℕ} {p : Config}

theorem diagram_eq (b : Bool) (j n t : ℕ) :
    Form.test p (diagram g i b j n t) =
      see n (atPt g i p b j - atPt g i p (!b) t) - 10*p.d := by
  cases b <;>
    simp only [diagram,Bool.not_false,Bool.not_true,Form.test,read_projection,
      atPt,ite_true,ite_false,Bool.false_eq_true,val_neg,see,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    norm_num [val] <;> ring

theorem separation_eq (j n : ℕ) :
    Form.test p (separation g i j n) =
      2 * (rho * (5*p.d)) - see n (atPt g i p true j) := by
  simp only [separation,Form.test,vzero,val_neg,read_projection,see,atPt,ite_true,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  norm_num [val,rho]
  ring

theorem start (seeBoth : Visible g i p) (bad : Distant g i p) : Open g i p init := by
  intro z
  cases z with
  | far j =>
    obtain ⟨n,hn,reach⟩ := maximal (atPt g i p true j) j
    refine ⟨n,hn,?_⟩
    intro hj
    rw [separation_eq]
    linarith only [reach,bad j hj]
  | hit b j =>
    by_cases hj : j ∈ corners
    · obtain ⟨k,hk,z⟩ := seeBoth b j hj
      refine ⟨k,hk,?_⟩
      intro _ n hn
      obtain ⟨u,hu,x⟩ := z n hn
      exact ⟨u,hu,by rw [diagram_eq];exact sub_nonpos.mpr x⟩
    refine ⟨0,by simp [init],?_⟩
    exact fun h => (hj h).elim

end Oct.One
#print axioms Oct.One.start
