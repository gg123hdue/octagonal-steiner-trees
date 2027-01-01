import OctLatticeSector

/-!
Two terminal-side contact rays in a common minor sector and their quantitative distance deficit.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Sector

/-- S is the set of available displacements from the shared terminal,
in the single normalized frame used for both blocks. -/
inductive Pattern (S : V → Prop) : V → Prop
  | nr (b : S B) (c : S C) : Pattern S north
  | nl (b : S (mirrorX B)) (c : S (mirrorX C)) : Pattern S north
  | w (b : S (-B)) (c : S C) : Pattern S west
  | e (b : S (-mirrorX B)) (c : S (mirrorX C)) : Pattern S east

def Pair (a b : V) (S T : V → Prop) :=
  ∃ x y, S x ∧ T y ∧ Cone a b x ∧ Cone a b y ∧ N x = 1 ∧ N y = 1 ∧
    (N (x-y) = 0 ∨ N (x-y) = (1+q^2)/4 ∨ N (x-y) = u)

variable {a b : V} {S T : V → Prop}

theorem Pair.swap (h : Pair a b S T) : Pair b a T S := by
  obtain ⟨x,y,s,t,c,d,p,g,h⟩ := h
  exact ⟨y,x,t,s,d.swap,c.swap,g,p,by rwa [N_sub_comm]⟩

private theorem nw (s : S C) (t : T C) : Pair north west S T :=
  ⟨_,_,s,t,c_left,c_left,c_norm,c_norm,.inl (by simp)⟩

private theorem n'w (s : S (mirrorX B)) (t : T C) : Pair north west S T :=
  ⟨_,_,s,t,b_left,c_left,(flip.norm _).trans b_norm,c_norm,.inr (.inl near)⟩

private theorem ne (s : S B) (t : T (mirrorX C)) : Pair north east S T :=
  ⟨_,_,s,t,b_right,c_right,b_norm,(flip.norm _).trans c_norm,.inr (.inl near_right)⟩

private theorem n'e (s : S (mirrorX C)) (t : T (mirrorX C)) : Pair north east S T :=
  ⟨_,_,s,t,c_right,c_right,(flip.norm _).trans c_norm,(flip.norm _).trans c_norm,
    .inl (by simp)⟩

private theorem we (s : S (-B)) (t : T (-mirrorX B)) : Pair west east S T :=
  ⟨_,_,s,t,below,below_right,(N_neg _).trans b_norm,
    (N_neg _).trans ((flip.norm _).trans b_norm),.inr (.inr between)⟩

theorem select (p : Pattern S a) (r : Pattern T b) (d : a ≠ b) : Pair a b S T := by
  cases p with
  | nr a b =>
    cases r with
    | nr t₁ t₂ => exact (d rfl).elim
    | nl t₁ t₂ => exact (d rfl).elim
    | w t₁ t₂ => exact nw b t₂
    | e t₁ t₂ => exact ne a t₂
  | nl a b =>
    cases r with
    | nr t₁ t₂ => exact (d rfl).elim
    | nl t₁ t₂ => exact (d rfl).elim
    | w t₁ t₂ => exact n'w a t₂
    | e t₁ t₂ => exact n'e b t₂
  | w a b =>
    cases r with
    | nr t₁ t₂ => exact (nw t₂ b).swap
    | nl t₁ t₂ => exact (n'w t₁ b).swap
    | w t₁ t₂ => exact (d rfl).elim
    | e t₁ t₂ => exact we a t₁
  | e a b =>
    cases r with
    | nr t₁ t₂ => exact (ne t₁ b).swap
    | nl t₁ t₂ => exact (n'e t₂ b).swap
    | w t₁ t₂ => exact (we t₁ a).swap
    | e t₁ t₂ => exact (d rfl).elim

theorem short {x y : V}
    (h : N (x-y) = 0 ∨ N (x-y) = (1+q^2)/4 ∨ N (x-y) = u) : N (x-y) ≤ u := by
  rcases h with h|h|h
  · exact h.trans_le u_pos.le
  · exact h.trans_le near_le
  exact h.le

private theorem larger {x y : V} (m : N x = 1) (k : N (x-y) ≤ u)
    {s t : ℝ} (p : 0 < t) (q : t ≤ s) :
    N (s • x - t • y) ≤ s - (1-u)*t := by
  have e : s • x - t • y = (s-t) • x + t • (x-y) := by
    rw [sub_smul,smul_sub]
    abel
  rw [e]
  refine (N_add_le _ _).trans ?_
  rw [N_smul,N_smul,abs_of_nonneg (sub_nonneg.mpr q),abs_of_pos p,m]
  linarith only [mul_le_mul_of_nonneg_left k p.le]

theorem margin {x y : V} (m : N x = 1) (n : N y = 1) (k : N (x-y) ≤ u)
    {s t : ℝ} (a : 0 < s) (b : 0 < t) :
    N (s • x - t • y) ≤ max s t - (1-u)*min s t := by
  rcases le_total t s with h|h
  · rw [max_eq_left h,min_eq_right h]
    exact larger m k b h
  rw [max_eq_right h,min_eq_left h,N_sub_comm]
  exact larger n (by rwa [N_sub_comm]) a h

theorem shorter {x y : V} (m : N x = 1) (n : N y = 1) (k : N (x-y) ≤ u)
    {s t : ℝ} (a : 0 < s) (b : 0 < t) :
    N (s • x - t • y) < max s t :=
  (margin m n k a b).trans_lt (sub_lt_self _
    (mul_pos (sub_pos.mpr strict) (lt_min a b)))

def seen (F : V → V) (S : V → Prop) (y : V) := ∃ x, S x ∧ F x = y

theorem Pair.restore {F : V → V} (m : Move F)
    (h : Pair (F a) (F b) (seen F S) (seen F T)) : Pair a b S T := by
  obtain ⟨_,_,⟨x,s,rfl⟩,⟨y,t,rfl⟩,c,d,e,f,z⟩ := h
  rw [← m.sub,m.norm] at z
  exact ⟨x,y,s,t,Cone.preimage m c,Cone.preimage m d,(m.norm _).symm.trans e,
    (m.norm _).symm.trans f,z⟩

end Sector

end Assembly

end
end Oct.Lattice
