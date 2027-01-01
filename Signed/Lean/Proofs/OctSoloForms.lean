import OctExampleModel

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

/-- Integer rows in the five variables a/16, b/16, t₁, t₂, Δ/5. -/
structure Form where
  a : Alg
  b : Alg
  x : Alg
  y : Alg
  d : Alg
  deriving DecidableEq

structure Config where
  a : ℝ
  b : ℝ
  x : ℝ
  y : ℝ
  d : ℝ

def Form.test (p : Config) (m : Form) : ℝ :=
  val m.a * p.a + val m.b * p.b + val m.x * p.x + val m.y * p.y + val m.d * p.d

def Form.plus (m n : Form) : Form :=
  ⟨m.a+n.a,m.b+n.b,m.x+n.x,m.y+n.y,m.d+n.d⟩

def Form.scale (z : Alg) (m : Form) : Form :=
  ⟨prod z m.a,prod z m.b,prod z m.x,prod z m.y,prod z m.d⟩

def nullForm : Form := ⟨0,0,0,0,0⟩

theorem test_plus (p : Config) (m n : Form) :
    Form.test p (m.plus n) = Form.test p m + Form.test p n := by
  simp only [Form.test,Form.plus,val_add]
  ring

theorem test_scale (p : Config) (m : Form) (z : Alg) :
    Form.test p (m.scale z) = val z * Form.test p m := by
  simp only [Form.test,Form.scale,val_prod]
  ring

theorem vzero : val 0 = 0 := by simp [val]

theorem test_null (p : Config) : Form.test p nullForm = 0 := by
  simp [Form.test,nullForm,vzero]

def Form.hard (z : Form) : Bool :=
  decide (z.a=0) && decide (z.b=0) && decide (z.x=0) && decide (z.y=0) &&
    between (sint 1) (prod (sint 100) z.d)

theorem hard_false {p : Config} {z : Form} (hp : 0 < p.d) (h : z.hard)
    (le : Form.test p z ≤ 0) : False := by
  simp only [Form.hard,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hx⟩,hy⟩,hz⟩ := h
  have w := between_sound hz
  norm_num [val_prod] at w
  simp only [Form.test,ha,hb,hx,hy,vzero,zero_mul,zero_add] at le
  exact (not_lt_of_ge le) (mul_pos (by linarith) hp)

def shape (g i : ℕ) (p : Config) : Prop :=
  g=5 ∧ i=1 ∧
  64*p.a=(22+6*r)*p.d ∧ 64*p.b=(12+16*r)*p.d ∧
  4*p.x=(-18-21*r)*p.d ∧ 4*p.y=(40+15*r)*p.d

end Oct.One
#print axioms Oct.One.hard_false
