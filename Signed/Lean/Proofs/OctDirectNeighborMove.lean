import OctDirectCross
import OctDirectPair
import OctSymmetry

/-! Displacements P and Q are relative to O and E respectively.
A zero external vector pays the length of the extra connector back to E. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Direct
open Oct.Lattice
local notation "V" => (ℝ × ℝ)

def DeltaCross (H : V → ℝ) (e : ℝ) (A Y Z P Q : V) :=
  H (A-P) + H P + H ((e,0)+Q-P) + H (Y-Q) + H (Z-Q) -
    (H A + H (e,0) + H Y + H Z)

def Gain (e : ℝ) (A Y Z P Q : V) : Prop :=
  DeltaCross N e A Y Z P Q < 0 ∨
  (DeltaCross N e A Y Z P Q = 0 ∧ DeltaCross Eucl e A Y Z P Q < 0)

variable {e a b c d ε x y : ℝ} {A Y Z P Q : V}

private theorem swap_delta (H : V → ℝ) :
    DeltaCross H e A Z Y P Q = DeltaCross H e A Y Z P Q := by
  unfold DeltaCross;ring

theorem Gain.swap (h : Gain e A Y Z P Q) : Gain e A Z Y P Q := by
  rwa [Gain,swap_delta N,swap_delta Eucl]

private theorem reflect_delta (H : V → ℝ) (m : ∀ z : V, H (z.1,-z.2) = H z) :
    DeltaCross H e (A.1,-A.2) (Y.1,-Y.2) (Z.1,-Z.2) (P.1,-P.2) (Q.1,-Q.2) =
      DeltaCross H e A Y Z P Q := by
  let T : V → V := fun z => (z.1,-z.2)
  have east : T (e,0) = (e,0) := by simp [T]
  have mv : Move T := flipY_move
  have eq : ∀ z, H (T z) = H z := m
  change DeltaCross H e (T A) (T Y) (T Z) (T P) (T Q) = _
  unfold DeltaCross
  have line : (e,0) + T Q - T P = T ((e,0)+Q-P) := by rw [mv.sub,mv.add_eq,east]
  rw [← mv.sub,← mv.sub Y,← mv.sub Z,line]
  simp only [eq]

theorem Gain.flip (h : Gain e (A.1,-A.2) (Y.1,-Y.2) (Z.1,-Z.2) P Q) :
    Gain e A Y Z (P.1,-P.2) (Q.1,-Q.2) := by
  have back (x : V) : (x.1,- -x.2) = x := by simp
  have l : ∀ x : V, Eucl (x.1,-x.2) = Eucl x :=
    fun x => by simp [Eucl,dot]
  have k := reflect_delta (e:=e) (A:=(A.1,-A.2)) (Y:=(Y.1,-Y.2)) (Z:=(Z.1,-Z.2))
    (P:=P) (Q:=Q)
  have n := k N flipY_move.norm
  have t := k Eucl l
  simp only [back] at n t
  rwa [Gain,n,t]

private theorem step_size {t : ℝ} (pos : 0 < t) (small : 2*t < ε) :
    N (t,t) < ε ∧ N (-t,t) < ε := by
  simp only [N,abs_neg,abs_of_pos pos,max_self,min_self]
  constructor <;> linarith [mul_lt_mul_of_pos_right q_lt pos]

theorem upper_move (Z : V) (he : 0 < e) (ha : 0 < a)
    (hx : 0 ≤ x) (hy : x < y) (heps : 0 < ε) :
    ∃ P Q : V, N P < ε ∧ N Q < ε ∧ DeltaCross N e (0,a) (x,y) Z P Q < 0 := by
  let m := min ε (min e (min a (y-x)))
  have pos : 0 < m := lt_min heps (lt_min he (lt_min ha (sub_pos.mpr hy)))
  let t := m/4
  have ht : 0 < t := by unfold t;positivity
  have tiny : 2*t < m := by unfold t; linarith
  simp only [m,lt_min_iff] at tiny
  obtain ⟨small,E,H,K⟩ := tiny
  obtain ⟨l,r'⟩ := step_size ht small
  refine ⟨(t,t),(-t,t),l,r',sub_neg.mpr ?_⟩
  have eq : (e,0) + ((-t,t):V) - (t,t) = (e-2*t,0) := by ext <;> simp; ring
  have k : Z - ((-t,t):V) = Z + (t,-t) := by ext <;> simp [sub_eq_add_neg]
  have g : ((x,y):V) - (-t,t) = (x+t,y-t) := by ext <;> simp
  have u : ((0,a):V) - (t,t) = (-t,a-t) := by ext <;> simp
  rw [eq,k,g,u]
  exact cross_shorter Z ht E H hx K

theorem diagonal_move (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (heps : 0 < ε) :
    ∃ P Q : V, N P < ε ∧ N Q < ε ∧ Gain e (0,a) (b,b) (c,-c) P Q := by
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
  obtain ⟨eq,lt⟩ := cross_diagonal ht H (by linarith : t < b) C
  refine ⟨(t,t),(t,t),l,l,.inr ?_⟩
  have bdiff : ((b,b):V) - (t,t) = (b-t,b-t) := rfl
  simp only [DeltaCross,add_sub_cancel_right,k,g,bdiff,sub_eq_zero,sub_neg]
  exact ⟨by linarith only [eq],by linarith only [lt]⟩

theorem two_cross_move (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (heps : 0 < ε) :
    ∃ P Q : V, N P < ε ∧ N Q < ε ∧ DeltaCross N e (0,a) (0,b) 0 P Q < 0 :=
  upper_move 0 he ha le_rfl hb heps

end Oct.Direct
