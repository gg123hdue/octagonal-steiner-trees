import OctGuardReady
import MarkedProper

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

open Oct.Lattice
variable {M J : Type} [Fintype M] [DecidableEq M] [Fintype J]
    {A : Tree M J} {many : 6 ≤ Fintype.card M} {k : ℕ} {d : ℝ}

def Smallest (A : Tree M J) (k : ℕ) : Prop := ∀ i < k, ¬ Visit A i

theorem smallest (many : 6 ≤ Fintype.card M) (start : Visit A k) :
    ∃ j d, Max A many j d ∧ Smallest A j := by
  have ne : ∃ j, Visit A j := ⟨k,start⟩
  have seen := Nat.find_spec ne
  obtain ⟨d,u⟩ := seen.highest many
  exact ⟨_,d,u,fun _ h => Nat.find_min ne h⟩

theorem Max.retile (h : Max A many k d) (nc : NoCollision (Fintype.card M))
    (no : Smallest A k)
    {T : Mesh (Space M k)} {w : FixedState M J T}
    (u : w ∈ completion A T (marks M k))
    (eq : Oct.alpha * price (base T w.1) (marked M (Fin k)) = 1)
    (r : (reward many k T).goal w.1 = d) :
    ∃ U : Mesh (Space M k), FlipRun w.1 T.faces U.faces ∧
      Positive U.faces (dev w.1) ∧ ∀ i, sqLen (w.1 i) < 4 := by
  have z := h.protect nc u eq r
  have low : 2 ≤ Fintype.card M := by omega
  have tips := z.tips low
  rcases proper_final low (completion_states u) z.level tips with
    ⟨U,Z,link,_,_,p,b⟩ | ⟨W,dW,fW,B,b,q,Z,size,f,m,p⟩
  · refine ⟨U,link,p,fun i => (N_sq_bounds _).1.trans_lt ?_⟩
    nlinarith [N_nonneg (w.1 i),b i]
  · obtain ⟨j,c,t⟩ := visit f m p tips
    have count : Fintype.card (Space M k) = Fintype.card M + 1 + k := by
      simp [Space,Labels,Fintype.card_sum,Fintype.card_option]
    exact (no j (by omega) t).elim

end Oct.FixedType.Barrier