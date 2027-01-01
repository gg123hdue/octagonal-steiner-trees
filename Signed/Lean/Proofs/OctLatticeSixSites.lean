import MotionSharp

/-! The six-terminal coordinates, all fifteen distances, and the nine model edges. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Model
open Oct.Lattice Marked Motion.PlaneLift
open scoped Classical

/-- Terminal displacements in the unscaled model. -/
def b : ℝ × ℝ := (r/4,1/2+r/4)
def c : ℝ × ℝ := (-(1+r)/4,3/4)

def p₀ : Plane := ⟨0⟩
def p₁ : Plane := ⟨b⟩
def p₂ : Plane := ⟨c⟩
def p₃ : Plane := ⟨c+b⟩
def p₄ : Plane := ⟨c+c⟩
def p₅ : Plane := ⟨c+c+b⟩

/-- The six terminals, before taking any quotient or minimizing. -/
def six : Finset Plane := {p₀,p₁,p₂,p₃,p₄,p₅}

def w : ℝ × ℝ := (-(2+r)/8,(2+r)/8)
def J₀ : Plane := ⟨(0,1/2)⟩
def J₁ : Plane := ⟨J₀.pt+w⟩
def J₂ : Plane := ⟨J₁.pt+J₀.pt⟩
def J₃ : Plane := ⟨J₂.pt+w⟩

/-- First the terminal arms, then the three junction edges. -/
def arms : List (Plane × Plane) :=
  [(p₀,J₀),(p₁,J₀),(p₂,J₁),(p₃,J₂),(p₄,J₃),(p₅,J₃),
    (J₀,J₁),(J₁,J₂),(J₂,J₃)]

private theorem up {v : ℝ × ℝ} {s : ℝ}
    (hx : 0 ≤ v.1) (hy : v.1 ≤ v.2) (val : v.2 + q * v.1 = s) :
    N v = s := by
  rw [N,abs_of_nonneg hx,abs_of_nonneg (hx.trans hy),
    max_eq_right hy,min_eq_left hy,val]

private theorem north {v : ℝ × ℝ} {s : ℝ}
    (hx : v.1 ≤ 0) (hy : -v.1 ≤ v.2) (val : v.2 + q * (-v.1) = s) :
    N v = s := by
  rw [N,abs_of_nonpos hx,abs_of_nonneg ((neg_nonneg.mpr hx).trans hy),
    max_eq_right hy,min_eq_left hy,val]

private theorem west {v : ℝ × ℝ} {s : ℝ}
    (hx : 0 ≤ v.2) (hy : v.2 ≤ -v.1) (val : -v.1 + q * v.2 = s) :
    N v = s := by
  rw [N,abs_of_nonpos (neg_nonneg.mp (hx.trans hy)),abs_of_nonneg hx,
    max_eq_left hy,min_eq_right hy,val]

private theorem low {v : ℝ × ℝ} {s : ℝ}
    (hx : v.2 ≤ 0) (hy : v.1 ≤ v.2) (val : -v.1 + q * (-v.2) = s) :
    N v = s := by
  rw [N,abs_of_nonpos (hy.trans hx),abs_of_nonpos hx,max_eq_left (neg_le_neg hy),
    min_eq_right (neg_le_neg hy),val]

private theorem down {v : ℝ × ℝ} {s : ℝ}
    (hx : v.1 ≤ 0) (hy : v.2 ≤ v.1) (val : -v.2 + q * (-v.1) = s) :
    N v = s := by
  rw [N,abs_of_nonpos hx,abs_of_nonpos (hy.trans hx),max_eq_right (neg_le_neg hy),
    min_eq_left (neg_le_neg hy),val]

local macro "digits" : tactic => `(tactic|
  (simp [p₀,p₁,p₂,p₃,p₄,p₅,J₀,J₁,J₂,J₃,b,c,w,q,u] <;>
    linarith only [r_lo,r_hi,r_sq]))

theorem d01 : dist p₀ p₁ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply up <;> digits

theorem d02 : dist p₀ p₂ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d03 : dist p₀ p₃ = 1+u := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d04 : dist p₀ p₄ = 2 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d05 : dist p₀ p₅ = 2+u := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d12 : dist p₁ p₂ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply low <;> digits

theorem d13 : dist p₁ p₃ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d14 : dist p₁ p₄ = 2*r-1 := by
  rw [dist_comm,Plane.dist_def]
  apply west <;> digits

theorem d15 : dist p₁ p₅ = 2 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d23 : dist p₂ p₃ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply up <;> digits

theorem d24 : dist p₂ p₄ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d25 : dist p₂ p₅ = 1+u := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d34 : dist p₃ p₄ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply low <;> digits

theorem d35 : dist p₃ p₅ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem d45 : dist p₄ p₅ = 1 := by
  rw [dist_comm,Plane.dist_def]
  apply up <;> digits

theorem arm0 : dist p₀ J₀ = 1/2 := by
  rw [Plane.dist_def]
  apply down <;> digits

theorem arm1 : dist p₁ J₀ = 1/2 := by
  rw [Plane.dist_def]
  apply up <;> digits

theorem arm2 : dist p₂ J₁ = 1/4 := by
  rw [Plane.dist_def]
  apply down <;> digits

theorem arm3 : dist p₃ J₂ = 1/4 := by
  rw [Plane.dist_def]
  apply up <;> digits

theorem arm4 : dist p₄ J₃ = 1/2 := by
  rw [Plane.dist_def]
  apply down <;> digits

theorem arm5 : dist p₅ J₃ = 1/2 := by
  rw [Plane.dist_def]
  apply up <;> digits

theorem arm6 : dist J₀ J₁ = (1+r)/4 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

theorem arm7 : dist J₁ J₂ = 1/2 := by
  rw [dist_comm,Plane.dist_def]
  apply up <;> digits

theorem arm8 : dist J₂ J₃ = (1+r)/4 := by
  rw [dist_comm,Plane.dist_def]
  apply north <;> digits

/-- The paper's ordered pairs and the finite checker's witnesses coincide. -/
theorem check_sites : [p₀,p₁,p₂,p₃,p₄,p₅] = Six.marks := rfl

theorem check_arms : arms = Six.rods := rfl

theorem check_terminals : six = Six.terminals := by
  rw [Six.terminals,← check_sites]
  simp [six]

/-- All nine lengths, with the same ordering as the finite checker. -/
theorem check_lengths : Six.rods.map (fun e => dist e.1 e.2) =
    [1/2,1/2,1/4,1/4,1/2,1/2,(1+r)/4,1/2,(1+r)/4] := by
  rw [← check_arms]
  simp only [arms,List.map_cons,List.map_nil,arm0,arm1,arm2,arm3,arm4,arm5,arm6,arm7,arm8]

/-- The values in the six nonunit entries of the paper's distance table. -/
theorem check_other :
    [dist p₀ p₃,dist p₀ p₄,dist p₀ p₅,dist p₁ p₄,dist p₁ p₅,dist p₂ p₅] =
    [1+u,2,2+u,2*r-1,2,1+u] := by rw [d03,d04,d05,d14,d15,d25]

end Oct.Model
