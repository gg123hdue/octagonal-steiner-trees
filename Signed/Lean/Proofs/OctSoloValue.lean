import OctSoloVisible

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

def first (j : ℕ) := timesV (22,6) (cardPt 5 1 false j)
def second (j : ℕ) := ((-288,-336),(640,240)) + timesV (12,16) (cardPt 5 1 true j)
def nearValue : Alg := (576,-160)

theorem cost_factor : val nearValue = 320 * rho := by
  norm_num [nearValue,val,rho]
  ring

theorem bound_at_three : N (readV (second 3)) ≤ val nearValue :=
  below_sound (by decide +kernel)

theorem example_all {j : ℕ} (m : j ∈ tips) :
    val nearValue ≤ N (readV (second j)) :=
  above_sound (List.all_eq_true.mp
    (show tips.all (fun k => above nearValue (second k)) by decide +kernel) j m)

variable {g i : ℕ} {p : Config}

theorem rigid_first (h : shape g i p) (j : ℕ) :
    atPt g i p false j = (p.d/64) • readV (first j) := by
  obtain ⟨rfl,rfl,ha,-⟩ := h
  have aa : p.a=(p.d/64)*val (22,6) := by norm_num [val]; linarith
  simp only [atPt,first,read_times,aa,Bool.false_eq_true,ite_false,mul_smul]

theorem rigid_second (h : shape g i p) (j : ℕ) :
    atPt g i p true j = (p.d/64) • readV (second j) := by
  obtain ⟨rfl,rfl,-,hb,hx,hy⟩ := h
  have bb : p.b=(p.d/64)*val (12,16) := by norm_num [val]; linarith
  have base : (p.x,p.y) = (p.d/64) • readV ((-288,-336),(640,240)) := by
    ext <;> norm_num [readV,val] <;> linarith only [hx,hy]
  simp only [atPt,second,read_add,read_times,bb,ite_true,mul_smul,smul_add,base]

theorem rigid_term (hp : p.pos) (h : shape g i p) :
    N (atPt g i p true 3) ≤ rho * (5*p.d) := by
  have d : 0 ≤ p.d/64 := div_nonneg hp.2.2.le (by norm_num)
  rw [rigid_second h,N_smul,abs_of_nonneg d]
  have e := mul_le_mul_of_nonneg_left bound_at_three d
  rw [cost_factor] at e
  linarith only [e]

end Oct.One
#print axioms Oct.One.rigid_term
#print axioms Oct.One.example_all
