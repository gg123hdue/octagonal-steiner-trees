import OctLatticeParameter

/-!
Exact positions of the contact rays strictly inside the three possible splitting sectors.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Sector

abbrev V := ℝ × ℝ
def north : V := (0,1)
def west : V := (-u,-u)
def east : V := (u,-u)
def mirrorX (v : V) : V := (-v.1,v.2)

theorem flip : Move mirrorX := flipX_move
@[simp] theorem twice (v : V) : mirrorX (mirrorX v) = v := by simp [mirrorX]
@[simp] theorem flip_north : mirrorX north = north := by simp [north,mirrorX]
@[simp] theorem flip_west : mirrorX west = east := by simp [west,east,mirrorX]
@[simp] theorem flip_east : mirrorX east = west := by simp [west,east,mirrorX]
@[simp] theorem flip_neg (v : V) : mirrorX (-v) = -mirrorX v := by simp [mirrorX]

/-- A strictly interior ray of the convex sector between two inward arms. -/
def Cone (a b x : V) := ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • a + t • b

variable {a b x y : V} {S T : V → Prop} {F : V → V}

theorem Cone.swap (h : Cone a b x) : Cone b a x := by
  obtain ⟨s,t,p,q,e⟩ := h
  exact ⟨t,s,q,p,e.trans (add_comm _ _)⟩

theorem Cone.map (h : Cone a b x) (m : Move F) : Cone (F a) (F b) (F x) := by
  obtain ⟨s,t,p,q,e⟩ := h
  exact ⟨s,t,p,q,by rw [e,m.add_eq,m.scalar,m.scalar]⟩

theorem Cone.preimage (m : Move F) (h : Cone (F a) (F b) (F x)) : Cone a b x := by
  obtain ⟨G,k,left,_⟩ := m.inverse
  have e := h.map k
  rwa [left _,left _,left _] at e

abbrev B := Model.b
abbrev C := Model.c

theorem c_left : Cone north west C := by
  refine ⟨1+r/4,(2+r)/4,by linarith only [r_lo],by linarith only [r_lo],?_⟩
  ext <;> simp [C,Model.c,north,west,u] <;> nlinarith only [r_sq]

theorem b_left : Cone north west (mirrorX B) := by
  refine ⟨(1+r)/2,1/2,by linarith only [r_lo],by norm_num,?_⟩
  ext <;> simp [B,Model.b,north,west,mirrorX,u] <;> ring

theorem below : Cone west east (-B) := by
  refine ⟨1/2+r/4,r/4,by linarith only [r_lo],by linarith only [r_lo],?_⟩
  ext <;> simp [B,Model.b,west,east,u] <;> nlinarith only [r_sq]

theorem c_right : Cone north east (mirrorX C) := by simpa using c_left.map flip
theorem b_right : Cone north east B := by simpa using b_left.map flip
theorem below_right : Cone west east (-mirrorX B) := by simpa using (below.map flip).swap

theorem b_norm : N B = 1 := Six.b_len
theorem c_norm : N C = 1 := Six.c_len

theorem near : N (mirrorX B-C) = (1+q^2)/4 := by
  have k : mirrorX B-C = (1/4,q/4) := by ext <;> simp [mirrorX,B,C,Model.b,Model.c,q] <;> ring
  rw [k,N]
  have pos : 0 ≤ q/4 := by linarith [q_pos]
  have h : q/4 ≤ 1/4 := by linarith [q_lt]
  simp only [abs_of_nonneg pos,abs_of_pos (by norm_num : (0:ℝ)<1/4),
    max_eq_left h,min_eq_right h]
  ring

theorem near_right : N (B - mirrorX C) = (1+q^2)/4 := by
  rw [← flip.norm (B - mirrorX C),flip.sub,twice,near]

theorem between : N (-B - (-mirrorX B)) = u := by
  have k : -B - (-mirrorX B) = (-u,0) := by ext <;> simp [mirrorX,B,Model.b,u]; ring
  simp [k,N,u_pos.le,abs_of_nonneg u_pos.le]

theorem near_le : (1+q^2)/4 ≤ u := by
  unfold q u
  nlinarith only [r_lo,r_sq]

theorem strict : u < 1 := by unfold u; linarith only [r_hi]

end Sector

end Assembly

end
end Oct.Lattice
