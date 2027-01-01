import OctLatticeSectorTips
import OctLatticePair

/-!
Classifying a contact pair after the common axis has been selected.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Sector

variable {D : V → V} {S T : V → Prop} {a : V}

private theorem unit_sign {x : ℝ} (h : x^2 = 1) : x = 1 ∨ x = -1 := by
  rcases mul_eq_zero.mp (show (x-1)*(x+1)=0 by nlinarith only [h]) with e|e
  · exact .inl (sub_eq_zero.mp e)
  exact .inr (eq_neg_of_add_eq_zero_left e)

theorem axis (m : Move D) (fixed : (D north).1 = 0) :
    D = id ∨ D = mirrorX ∨ D = (fun v => -v) ∨ D = (fun v => -mirrorX v) := by
  let right : V := (1,0)
  have up : (D north).2 ^ 2 = 1 := by
    have eq := m.euclidean north
    rw [sqLen,fixed] at eq
    simpa [sqLen,north] using eq
  have hor : (D right).2 = 0 := by
    have bias := Skeleton.moved m right north
    rw [dot,fixed,mul_zero,zero_add] at bias
    have nonzero : (D north).2 ≠ 0 := by intro e; rw [e] at up;norm_num at up
    exact (mul_eq_zero.mp (bias.trans (by simp [dot,right,north]))).resolve_right nonzero
  have across : (D right).1 ^ 2 = 1 := by
    have eq := m.euclidean right
    rw [sqLen,hor] at eq
    simpa [sqLen,right] using eq
  have formula (x : V) : D x = (x.1 * (D right).1,x.2 * (D north).2) := by
    have split : x.1 • right + x.2 • north = x := by ext <;> simp [right,north]
    calc
      _ = D (x.1 • right + x.2 • north) := congrArg D split.symm
      _ = _ := by rw [m.add_eq,m.scalar,m.scalar]; ext <;> simp [fixed,hor]

  rcases unit_sign up with h|h <;> rcases unit_sign across with k|k
  · exact .inl (funext fun x => by rw [formula,h,k];simp)
  · exact .inr (.inl (funext fun x => by rw [formula,h,k];simp [mirrorX]))
  · exact .inr (.inr (.inr (funext fun x => by rw [formula,h,k];simp [mirrorX])))
  exact .inr (.inr (.inl (funext fun x => by rw [formula,h,k];ext <;> simp)))

theorem Local.invert (g : Local S a) : Local (fun v => S (-v)) (-a) := by
  cases g with
  | n b c => exact .s (by simpa) (by simpa)
  | w b c => exact .e b (by simpa)
  | s b c => rw [neg_neg]; exact .n b c
  | e b c => rw [neg_neg]; exact .w (by simpa) c

def Allowed (v : V) := v.2 = 1 ∨ v.2 = -u

theorem bottom : ¬ Allowed (-north) := by
  change ¬ ((-1 : ℝ) = 1 ∨ -1 = -u)
  rintro (h|h) <;> linarith only [h,strict]

theorem upper : ¬ Allowed (-west) := by
  simp [Allowed,west,u]
  constructor <;> linarith only [r_lo,r_hi]

private theorem plain (g : Local S a) (h : Allowed a) (has : ∀ x, S x → T x) :
    Pattern T a := by
  cases g with
  | n b c => exact .nr (has _ b) (has _ c)
  | w b c => exact .w (has _ b) (has _ c)
  | s => exact (bottom h).elim
  | e => exact (upper h).elim

private theorem reflected (g : Local S a) (h : Allowed a)
    (has : ∀ x, S x → T (mirrorX x)) : Pattern T (mirrorX a) := by
  cases g with
  | n b c => rw [flip_north]; exact .nl (has _ b) (has _ c)
  | w b c =>
    rw [flip_west]
    exact .e (by simpa using has _ b) (has _ c)
  | s => exact (bottom h).elim
  | e => exact (upper h).elim

theorem Local.align (g : Local S a) (m : Move D) (fixed : (D north).1 = 0)
    (h : Allowed (D a)) (has : ∀ x, S x → T (D x)) : Pattern T (D a) := by
  rcases axis m fixed with rfl|rfl|rfl|rfl
  · exact plain g h has
  · exact reflected g h has
  · exact plain g.invert h (fun x k => by simpa only [neg_neg] using has (-x) k)
  have r := reflected g.invert (T:=T) h (fun x k => by
    simpa only [flip_neg,neg_neg] using has (-x) k)
  rwa [flip_neg] at r

end Sector

end Assembly

end
end Oct.Lattice
