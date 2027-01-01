import MarkedProject
import BridgeTwigs

/-! Positive pendant length is a combinatorial guard on the signed
type. In an optimal network every other node is at least that far from
the tip, even if the ambient distance is a pseudometric. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Bridge.Rooted Oct.Extremal Oct.Arbor
open scoped Classical
variable {M J X : Type} [Fintype M] [Fintype J] {A : Tree M J}

theorem tip_bound {d : X → X → ℝ} (g : Travel d) {F : Tree.Node M J → X}
    {S : Finset X} (cheap : weight d (A.net F) ≤ steiner d S)
    (cover : ∀ x ∈ S, ∃ i, F (leaf i) = x)
    (i : Option M) (v : Tree.Node M J) (ne : v ≠ leaf i) :
    d (F (A.parent (leafKey A i))) (F (some (leafKey A i))) ≤ d (F (leaf i)) (F v) := by
  let e := leafKey A i
  have caseE := (leaf_iff A i e).mpr rfl
  let m := if leaf i = A.parent e then some e else A.parent e
  let F' : Tree.Node M J → X := fun k => if k = leaf i then F m else F k
  have other (k) (nk : k ≠ leaf i) : F' k = F k := ite_eq_right nk
  have same : F' (A.parent e) = F' (some e) := by
    have nl := no_loop A e
    rcases caseE with left|right
    · simp [F',m,left]
    · simp [F',m,right,nl.symm]
  let K := (F (leaf i),F v) :: A.net F'
  have links (w) : Linked K (F (leaf i)) (F (leaf w)) := by
    by_cases eq : leaf w = (leaf i : Tree.Node M J)
    · rw [eq]; exact Linked.self _ _
    have walk := (A.connected F' v).symm.trans (A.connected F' (leaf w))
    rw [other _ ne,other _ eq] at walk
    exact (linked_edge List.mem_cons_self).trans (walk.mono fun _ he => List.mem_cons_of_mem _ he)
  have net : Network S K := by
    intro x hx y hy
    obtain ⟨b,rfl⟩ := cover _ hx
    obtain ⟨c,rfl⟩ := cover _ hy
    exact (links b).symm.trans (links c)
  have bound := cheap.trans (steiner_le g net)
  have rest := sum_congr (rfl : univ.erase e = univ.erase e)
    (f:=fun a => d (F (A.parent a)) (F (some a))) (g:=fun a => d (F' (A.parent a)) (F' (some a)))
    (fun a ha => by
      have diff : leafKey A i ≠ a := (mem_erase.mp ha).1.symm
      have h := (leaf_iff A i a).not.mpr diff
      rw [other _ (Ne.symm (not_or.mp h).1),other _ (Ne.symm (not_or.mp h).2)])
  unfold K at bound
  rw [weight_cons,A.net_weight,A.net_weight,←add_sum_erase _ _ (mem_univ e),
    ←add_sum_erase _ (fun j => d (F' (A.parent j)) (F' (some j))) (mem_univ e),same,g.refl,
    zero_add,rest] at bound
  exact le_of_add_le_add_right bound

end Oct.Marked
