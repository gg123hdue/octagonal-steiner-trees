import OctDartsForms

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Oct.One.Darts
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted Oct.Example
open scoped Classical
local notation "V" => ℝ × ℝ

/-- A certificate of four consequences of equality. The signs of the
cofactors do not need any independent determinant formula. -/
abbrev Coordinate := Form → Alg

def tri (x y z : Coordinate) (u v w : Form) :=
  prod (x u) (prod (y v) (z w)-prod (y w) (z v)) -
    prod (x v) (prod (y u) (z w)-prod (y w) (z u)) +
    prod (x w) (prod (y u) (z v)-prod (y v) (z u))

def multipliers (x y z : Coordinate) : List Form → List Alg
  | a::b::c::d::_ => [tri x y z b c d,-tri x y z a c d,tri x y z a b d,-tri x y z a b c]
  | _ => []

def span (M : List Form) (c x y z : Coordinate) (w : Form) :=
  let t := pack (multipliers x y z M) M
  (active (c t) || active (-(c t))) && decide (t.scale (c w) = w.scale (c t))

theorem span_sound {p : Config} {M : List Form} {c x y z : Coordinate} {w : Form}
    (h : span M c x y z w) (zero : ∀ u ∈ M, Form.test p u = 0) :
    Form.test p w = 0 := by
  simp only [span,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  let t := pack (multipliers x y z M) M
  have ne : val (c t) ≠ 0 := by
    rcases h.1 with a|a
    · exact (active_pos a).ne'
    have q : 0 < val (-(c t)) := active_pos a
    rw [val_neg] at q
    linarith
  have eq := congrArg (Form.test p) h.2
  rw [test_scale,test_scale,pack_zero _ zero,mul_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left ne

def goals (w : Values) : Form × Form × Form × Form :=
  (⟨prod (sint 16) w.d,0,0,0,-prod (sint 5) w.x⟩,
   ⟨0,prod (sint 16) w.d,0,0,-prod (sint 5) w.y⟩,
   ⟨0,0,w.d,0,-prod (sint 5) w.t.1⟩,
   ⟨0,0,0,w.d,-prod (sint 5) w.t.2⟩)

def fixedShape (w : Values) (p : Config) :=
  16*val w.d*p.a = 5*val w.x*p.d ∧
  16*val w.d*p.b = 5*val w.y*p.d ∧
  val w.d*p.x = 5*val w.t.1*p.d ∧
  val w.d*p.y = 5*val w.t.2*p.d

def fullRank (w : Values) (M : List Form) :=
  span M Form.a Form.b Form.x Form.y (goals w).1 &&
  span M Form.b Form.a Form.x Form.y (goals w).2.1 &&
  span M Form.x Form.a Form.b Form.y (goals w).2.2.1 &&
  span M Form.y Form.a Form.b Form.x (goals w).2.2.2

theorem detected {p : Config} {M : List Form} {w : Values}
    (h : fullRank w M) (zero : ∀ u ∈ M, Form.test p u = 0) : fixedShape w p := by
  simp only [fullRank,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,x⟩,y⟩ := h
  have A := span_sound a zero
  have B := span_sound b zero
  have X := span_sound x zero
  have Y := span_sound y zero
  norm_num [goals,Form.test,vzero,val_neg,val_prod] at A B X Y
  exact ⟨by linarith only [A],by linarith only [B],by linarith only [X],by linarith only [Y]⟩

end Oct.One.Darts
#print axioms Oct.One.Darts.detected
