import MotionSpokePath
import BridgeTwigs

/-! The first junction of a rooted full tree reaches every leaf
through junctions only. This gives the required supporting chain
without assumptions on embeddedness or separation of images. -/

set_option autoImplicit false
noncomputable section
open Oct.Bridge.Rooted
namespace Oct.Motion.Spoke

variable {V M J : Type} [DecidableEq V] {A : Tree M J} {T : Mesh V}
    {p : V → XY} {z : V} {H : Form} {g : Node M J → T.Pt}

theorem converse {u v : T.Pt} (h : Sight T p u v) : Sight T p v u := by
  unfold Sight
  rw [Oct.Rounded.G_sub_comm]
  exact (T.reaches 0 p v u).comm.trans h

theorem head_reaches {j : J} (base : Heads A j)
    (line : ∀ e, Sight T p (g (A.parent e)) (g (some e)))
    (inner : ∀ k : J, 0 < H (vec p z (g (joint k)))) (k : J) :
    Above T p z H (g (joint j)) (g (joint k)) := by
  suffices ∀ n : ℕ, ∀ k : J, A.depth (.inr k) < n →
      Above T p z H (g (joint j)) (g (joint k)) from this _ k (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro k small; omega
  | succ n ih =>
    intro k small
    obtain ⟨u,eq⟩ := A.outgoing.surjective (.inr k)
    rcases u with _|⟨b,t⟩
    · have e : j = k := Sum.inr.inj ((Eq.symm base).trans eq)
      rw [e]
      exact .refl
    have lt : A.depth (.inr b) < A.depth (.inr k) := by
      rw [← eq]
      exact A.step _ _
    have side : Sight T p (g (joint b)) (g (joint k)) := by
      have along := line (.inr k)
      rw [← eq,Tree.parent,Equiv.symm_apply_apply,Option.map_some,eq] at along
      exact along
    exact Relation.ReflTransGen.tail (ih b (by omega)) ⟨side,inner b,(inner k).le⟩

theorem tree_above [Fintype M] [Fintype J] (many : 2 ≤ Fintype.card M)
    (line : ∀ e, Sight T p (g (A.parent e)) (g (some e)))
    (inner : ∀ k : J, 0 < H (vec p z (g (joint k))))
    (ends : ∀ k : Option M, 0 ≤ H (vec p z (g (leaf k)))) (i : Option M) :
    0 < H (vec p z (g (some (A.outgoing none)))) ∧
      Above T p z H (g (some (A.outgoing none))) (g (leaf i)) := by
  obtain ⟨j,hj⟩ := station_exists A many
  obtain ⟨k,step⟩ := hj.at_tip i
  have bound : Sight T p (g (joint k)) (g (leaf i)) := by
    rcases step with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
      exact line _
    · rw [a,b]
      exact converse (line _)
  rw [show A.outgoing none = .inr j from hj]
  exact ⟨inner j,Relation.ReflTransGen.tail (head_reaches hj line inner k)
    ⟨bound,inner k,ends i⟩⟩

end Oct.Motion.Spoke
