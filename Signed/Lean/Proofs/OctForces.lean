import OctPressure
import OctSmoothing

/-! Dual forces on embedded finite networks. No derivative oracle is
needed for the original octagonal norm. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Pressure
open Finset Filter Topology Oct.Lattice Smooth
variable {X Y : Type*}

theorem dot_add (a b c : Vec) : dot (a+b) c = dot a c + dot b c := by
  simp [dot]; ring
theorem dot_neg (a b : Vec) : dot (-a) b = - dot a b := by
  simp [dot]; ring
theorem dot_sub (a b c : Vec) : dot (a-b) c = dot a c - dot b c := by
  simp [dot]; ring
theorem dot_sub' (a b c : Vec) : dot a (b-c) = dot a b - dot a c := by
  simp [dot]; ring
theorem dot_add' (a b c : Vec) : dot a (b+c) = dot a b + dot a c := by
  simp [dot]; ring
theorem dot_smul (r : ℝ) (a b : Vec) : dot (r • a) b = r * dot a b := by
  simp [dot]; ring
theorem dot_smul' (r : ℝ) (a b : Vec) : dot a (r • b) = r * dot a b := by
  simp [dot]; ring
@[simp] theorem dot_zero (b : Vec) : dot 0 b = 0 := by simp [dot]

theorem dot_sum (s : Finset X) (f : X → Vec) (b : Vec) :
    dot (∑ i ∈ s, f i) b = ∑ i ∈ s, dot (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [sum_insert h, sum_insert h, dot_add, ih]

def Supports (z f : Vec) : Prop := dot f z = N z ∧ ∀ u, dot f u ≤ N u
abbrev Face := Fin 4 × Bool
def normal (i : Fin 4) : Vec := ![(1,q),(1,-q),(q,1),(-q,1)] i
def cov (a : Face) : Vec := if a.2 then normal a.1 else -normal a.1

theorem normal_dot (i : Fin 4) (u : Vec) : dot (normal i) u = E i u := by
  fin_cases i <;> simp [normal,dot,E] <;> ring
theorem cov_le (a : Face) (v : Vec) : dot (cov a) v ≤ N v := by
  unfold cov
  split
  · rw [normal_dot]; exact (le_abs_self _).trans (E_le _ v)
  · rw [dot_neg,normal_dot]; exact (neg_le_abs _).trans (E_le _ v)

theorem cov_attain (v : Vec) : ∃ a : Face, dot (cov a) v = N v := by
  obtain ⟨i,hi⟩ := E_attain v
  by_cases h : 0 ≤ E i v
  · exact ⟨(i,true), by simp [cov, normal_dot, ←hi, abs_of_nonneg h]⟩
  · exact ⟨(i,false), by simp [cov, dot_neg, normal_dot, ←hi, abs_of_neg (not_le.mp h)]⟩

theorem supports_convex [Fintype X] (f : X → Vec) {z : Vec} {w : X → ℝ}
    (hw : Mixture w) (hf : ∀ i, Supports z (f i)) :
    Supports z (∑ i, w i • f i) := by
  refine ⟨?_,?_⟩
  · rw [dot_sum]
    simp_rw [dot_smul, fun i => (hf i).1]
    rw [←sum_mul,hw.total,one_mul]
  · intro u
    rw [dot_sum]
    simp_rw [dot_smul]
    calc
      _ ≤ ∑ i, w i * N u := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          ((hf i).2 _) (hw.nonneg i)
      _ = N u := by rw [←sum_mul, hw.total, one_mul]

variable [Fintype X]

theorem pair_sum (s : Finset Y) (f : Y → X → Vec) (v : X → Vec) :
    pair (∑ i ∈ s, f i) v = ∑ i ∈ s, pair (f i) v := by
  unfold pair
  simp only [Finset.sum_apply,dot_sum]
  exact sum_comm

theorem pair_smul (t : ℝ) (a v : X → Vec) :
    pair (t • a) v = t * pair a v := by
  simp [pair,dot_smul,mul_sum]

theorem pair_move (f p v : X → Vec) (t : ℝ) :
    pair f (p + t • v) = pair f p + t * pair f v := by
  simp [pair,dot_add',dot_smul',mul_sum,sum_add_distrib]

variable [DecidableEq X]

def flow (a b : X) (u : Vec) : X → Vec :=
  Pi.single b u - Pi.single a u

omit [Fintype X] in
theorem flow_at (a b : X) (u : Vec) (x : X) :
    flow a b u x = (if x = b then u else 0) - (if x = a then u else 0) := by
  simp [flow,Pi.single_apply]

theorem pair_single (i : X) (u : Vec) (v : X → Vec) :
    pair (Pi.single i u) v = dot u (v i) := by
  unfold pair
  rw [sum_eq_single i]
  · simp
  · intro b _ h
    simp [h]
  · simp

theorem pair_flow (a b : X) (u : Vec) (v : X → Vec) :
    pair (flow a b u) v = dot u (v b - v a) := by
  have h : pair (flow a b u) v = pair (Pi.single b u) v - pair (Pi.single a u) v := by
    simp [flow,pair,dot_sub,sum_sub_distrib]
  rw [h,pair_single,pair_single,dot_sub']

omit [Fintype X] in
theorem flow_smul (a b : X) (u : Vec) (t : ℝ) :
    flow a b (t • u) = t • flow a b u := by
  funext x
  simp only [Pi.smul_apply,flow_at]
  split_ifs <;> simp

omit [Fintype X] in
theorem flow_sum (a b : X) (s : Finset Y) (f : Y → Vec) :
    flow a b (∑ i ∈ s, f i) = ∑ i ∈ s, flow a b (f i) := by
  funext x
  simp only [Finset.sum_apply, flow_at]
  by_cases hb : x=b <;> by_cases ha : x=a <;> simp [hb, ha]

end Oct.Pressure
