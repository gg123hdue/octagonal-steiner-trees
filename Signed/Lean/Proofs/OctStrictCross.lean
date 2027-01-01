import OctStrictCost
import OctDirectNeighbor

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct.Tie
open Oct.Lattice 
open scoped Classical
local notation "V" => (ℝ × ℝ)

/-- The diagonal tie at a cross strictly decreases every strictly convex
secondary cost with the very same displacement. -/
theorem strict_diagonal {a b c t : ℝ} (ht : 0 < t) (ha : 2*t < a)
    (hb : t < b) (hc : 2*t < c) {F : V → ℝ} (cost : StrictCost F) :
    F (-t,a-t) + F (t,t) + F (b-t,b-t) + F (c-t,-c-t) <
      F (0,a) + F (b,b) + F (c,-c) := by
  let n : V := (0,1)
  let u : V := (1,1)
  let v : V := (1,-1)
  have hx : det ((a-2*t) • n) ((-t) • v) ≠ 0 := by
    have vel : det ((a-2*t) • n) ((-t) • v) = (a-2*t)*t := by simp [det,n,v]
    rw [vel]; exact (mul_pos (sub_pos.mpr ha) ht).ne'
  have hy : det ((c-t) • v) ((-2*t) • n) ≠ 0 := by
    have vel : det ((c-t) • v) ((-2*t) • n) = (c-t)*(-2*t) := by simp [det,n,v]
    rw [vel]; exact (mul_neg_of_pos_of_neg (by linarith) (by linarith)).ne
  have nx : ((-t,a-t) : V) = (a-2*t) • n + (-t) • v := by ext <;> simp [n,v]; ring
  have ny : ((c-t,-c-t) : V) = (c-t) • v + (-2*t) • n := by ext <;> simp [n,v]; ring
  have nn (x : ℝ) : ((0,x):V) = x • n := by ext <;> simp [n]
  have nu (x : ℝ) : ((x,x):V) = x • u := by ext <;> simp [u]
  have nv (x : ℝ) : ((x,-x):V) = x • v := by ext <;> simp [v]
  rw [nx,ny,nu,nu,nn,nu,nv]
  have p := cost.strict hx
  have q := cost.strict hy
  simp only [cost.hom,abs_of_pos (sub_pos.mpr ha),abs_of_pos (sub_pos.mpr hb),
    abs_of_pos (show 0 < c-t by linarith),abs_of_neg (show -2*t < 0 by linarith),
    abs_neg,abs_of_pos ht,abs_of_pos (show 0<a by linarith),
    abs_of_pos (show 0<b by linarith),abs_of_pos (show 0<c by linarith)] at p q ⊢
  linarith only [p,q]

def Win (e : ℝ) (A Y Z P Q : V) : Prop :=
  DeltaCross N e A Y Z P Q < 0 ∨ (DeltaCross N e A Y Z P Q = 0 ∧
    ∀ {F : V → ℝ}, StrictCost F → DeltaCross F e A Y Z P Q < 0)

variable {e a b c d ε x y : ℝ} {A Y Z P Q : V}

theorem Win.swap (h : Win e A Y Z P Q) : Win e A Z Y P Q := by
  have rot (F : V → ℝ) : DeltaCross F e A Z Y P Q = DeltaCross F e A Y Z P Q := by
    unfold DeltaCross; ring
  rcases h with h|⟨h,k⟩
  · left; rwa [rot]
  right
  refine ⟨by rwa [rot],?_⟩
  intro F cost
  rw [rot]
  exact k cost

private theorem step_size {t : ℝ} (pos : 0 < t) (small : 2*t < ε) :
    N (t,t) < ε ∧ N (-t,t) < ε := by
  simp only [N,abs_neg,abs_of_pos pos,max_self,min_self]
  constructor <;> linarith [mul_lt_mul_of_pos_right q_lt pos]

theorem strict_move (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (heps : 0 < ε) :
    ∃ P Q : V, N P < ε ∧ N Q < ε ∧ Win e (0,a) (b,b) (c,-c) P Q := by
  let m := min ε (min a (min b c))
  have pos : 0 < m := lt_min heps (lt_min ha (lt_min hb hc))
  let t := m/4
  have ht : 0 < t := by unfold t;positivity
  have tiny : 2*t < m := by unfold t; linarith
  simp only [m,lt_min_iff] at tiny
  obtain ⟨small,H,B,C⟩ := tiny
  have l := (step_size ht small).1
  have k : ((0,a):V) - (t,t) = (-t,a-t) := by ext <;> simp
  have g : ((c,-c):V) - (t,t) = (c-t,-c-t) := by ext <;> simp
  have eq := (cross_diagonal ht H (by linarith : t < b) C).1
  refine ⟨(t,t),(t,t),l,l,.inr ?_⟩
  have bdiff : ((b,b):V) - (t,t) = (b-t,b-t) := rfl
  simp only [DeltaCross,add_sub_cancel_right,k,g,bdiff,sub_eq_zero,sub_neg]
  refine ⟨by linarith only [eq],?_⟩
  intro F cost
  have lt := strict_diagonal ht H (by linarith : t < b) C cost
  linarith only [lt]

end Oct.Direct.Tie
#print axioms Oct.Direct.Tie.strict_move
