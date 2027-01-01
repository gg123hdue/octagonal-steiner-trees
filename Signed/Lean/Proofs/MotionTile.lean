import MotionOpen

/-! Barycentric tests for a noncollinear developed triangle. -/

set_option autoImplicit false
noncomputable section
open Oct.Lattice
namespace Oct.Motion

theorem area_mix_right (a b x y : XY) (t : ℝ) :
    area a b (mix t x y) = (1-t)*area a b x + t*area a b y := by
  simp [area,det,mix]
  ring

theorem area_mix_left (a b x y : XY) (t : ℝ) :
    area a (mix t x y) b = (1-t)*area a x b + t*area a y b := by
  simp [area,det,mix]
  ring

structure Tile where
  a : XY
  b : XY
  c : XY
  nz : area a b c ≠ 0

namespace Tile
variable (d : Tile) {x y : XY} {t : ℝ}

def vertex : Fin 3 → XY
  | 0 => d.a
  | 1 => d.b
  | _ => d.c

def test : Fin 3 → XY → ℝ
  | 0 => alpha d.a d.b d.c
  | 1 => beta d.a d.b d.c
  | _ => gamma d.a d.b d.c

def closed (x : XY) : Prop := ∀ i, 0 ≤ d.test i x
def inside (x : XY) : Prop := ∀ i, 0 < d.test i x
def corner (x : XY) : Prop := ∃ i, x = d.vertex i

theorem cont (i : Fin 3) : Continuous (d.test i) := by
  have b : Continuous (beta d.a d.b d.c) :=
    (area_cont continuous_const continuous_id continuous_const).div_const _
  have c : Continuous (gamma d.a d.b d.c) :=
    (area_cont continuous_const continuous_const continuous_id).div_const _
  fin_cases i
  · exact (continuous_const.sub b).sub c
  · exact b
  · exact c

theorem at_vertex (i j : Fin 3) : d.test i (d.vertex j) = if i=j then 1 else 0 := by
  have l (v : XY) : area d.a d.a v = 0 := by simp [area,det]
  have r (v : XY) : area d.a v d.a = 0 := by simp [area,det]
  have w (v : XY) : area d.a v v = 0 := by simp [area,det,mul_comm]
  fin_cases i <;> fin_cases j <;> norm_num [test,vertex,alpha,beta,gamma,l,r,w,d.nz]

theorem affine (i : Fin 3) (t : ℝ) (x y : XY) :
    d.test i (mix t x y) = (1-t)*d.test i x + t*d.test i y := by
  fin_cases i
  · change alpha d.a d.b d.c _ = (1-t)*alpha d.a d.b d.c _ + t*alpha d.a d.b d.c _
    simp only [alpha,beta,gamma,area_mix_right,area_mix_left]
    ring
  · change beta d.a d.b d.c _ = (1-t)*beta d.a d.b d.c _ + t*beta d.a d.b d.c _
    rw [beta,beta,beta,area_mix_left]
    ring
  · change gamma d.a d.b d.c _ = (1-t)*gamma d.a d.b d.c _ + t*gamma d.a d.b d.c _
    rw [gamma,gamma,gamma,area_mix_right]
    ring

theorem off (i : Fin 3) : ∃ j : Fin 3, j ≠ i := by
  fin_cases i
  · exact ⟨1,by decide⟩
  · exact ⟨0,by decide⟩
  · exact ⟨0,by decide⟩

theorem not_corner (u : d.inside x) : ¬d.corner x := by
  rintro ⟨i,rfl⟩
  obtain ⟨j,ne⟩ := off i
  have h := u j
  rw [d.at_vertex,ite_eq_right ne] at h
  exact lt_irrefl _ h

theorem inside_mix (u : d.inside x) (v : d.closed y)
    (ht : 0 ≤ t) (hu : t < 1) : d.inside (mix t x y) := by
  intro i
  rw [d.affine]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) (u i)) (mul_nonneg ht (v i))

theorem segment (i j : Fin 3) (ht : 0 ≤ t) (hu : t ≤ 1) :
    d.closed (mix t (d.vertex i) (d.vertex j)) ∧ ¬d.inside (mix t (d.vertex i) (d.vertex j)) := by
  constructor
  · intro k
    rw [d.affine,d.at_vertex,d.at_vertex]
    split_ifs <;> linarith
  · intro h
    obtain ⟨k,hi,hj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    have hk := h k
    rw [d.affine,d.at_vertex,d.at_vertex,ite_eq_right hi,ite_eq_right hj,mul_zero,mul_zero,add_zero] at hk
    exact lt_irrefl _ hk

def midpoint := mix (1/2) d.a d.b

theorem middle :
    d.closed d.midpoint ∧ ¬d.inside d.midpoint ∧ ¬d.corner d.midpoint := by
  have k := d.segment 0 1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨k.1,k.2,?_⟩
  rintro ⟨i,e⟩
  have u := congrArg (d.test 0) e
  change d.test 0 (mix (1/2) (d.vertex 0) (d.vertex 1)) = d.test 0 (d.vertex i) at u
  rw [d.affine,d.at_vertex,d.at_vertex,d.at_vertex] at u
  split_ifs at u <;> norm_num at *

end Tile
end Oct.Motion
