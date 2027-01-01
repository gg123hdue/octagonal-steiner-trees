import MarkedTrivalent
import MarkedSteiner
import Mathlib.Data.List.Nodup

/-!
Among minimum-length networks choose one with the fewest listed edges.
Every edge is then indispensable, even if the distance is only a
pseudometric. These facts concern abstract networks, before any drawing.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {X : Type*} {d : X → X → ℝ} {A : Finset X}
  {K L : List (X × X)} {x y : X} {e : X × X}

structure Optimal (d : X → X → ℝ) (A : Finset X) (K : List (X × X)) : Prop where
  travel : Travel d
  network : Network A K
  cost : weight d K = steiner d A
  few : ∀ L, Network A L → weight d L ≤ weight d K → K.length ≤ L.length

theorem optimal_of_minimum (g : Travel d) (n : Network A K) (w : weight d K = steiner d A) :
    ∃ L, Optimal d A L := by
  have ex : ∃ k, ∃ L, Network A L ∧ weight d L = steiner d A ∧ L.length = k :=
    ⟨_,K,n,w,rfl⟩
  obtain ⟨L,h,c,e⟩ := Nat.find_spec ex
  refine ⟨L,g,h,c,?_⟩
  intro B t q
  rw [e]
  exact Nat.find_min' ex ⟨B,t,le_antisymm (q.trans_eq c) (steiner_le g t),rfl⟩

theorem optimal_exists [DecidableEq X] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (g : Travel d) (cont : Continuous (fun z : X × X => d z.1 z.2)) (A : Finset X) :
    ∃ K, Optimal d A K := by
  obtain ⟨K,n,w,_⟩ := network_min g cont A
  exact optimal_of_minimum g n w

namespace Optimal

theorem compare (h : Optimal d A K) (n : Network A L) : weight d K ≤ weight d L :=
  h.cost.trans_le (steiner_le h.travel n)

theorem perm (h : Optimal d A K) (e : K.Perm L) : Optimal d A L := by
  refine ⟨h.travel,h.network.perm e,(weight_perm d e).symm.trans h.cost,?_⟩
  intro B g w
  rw [← e.length_eq]
  exact h.few _ g (w.trans_eq (weight_perm d e).symm)

theorem swap (h : Optimal d A ((x,y)::K)) : Optimal d A ((y,x)::K) := by
  have eq : weight d ((y,x)::K) = weight d ((x,y)::K) := by
    simp only [weight_cons,h.travel.sym y x]
  refine ⟨h.travel,?_,eq.trans h.cost,fun L n t => h.few L n (t.trans_eq eq)⟩
  intro a ha b hb P all
  apply h.network a ha b hb P
  intro e he
  rcases List.mem_cons.mp he with rfl|k
  · exact (all (y,x) (List.mem_cons_self)).symm
  · exact all e (List.mem_cons_of_mem _ k)

theorem drop_impossible (h : Optimal d A (e::K)) : ¬ Network A K := by
  intro n
  have t := h.few K n (by rw [weight_cons];exact le_add_of_nonneg_left (h.travel.nn _ _))
  simp at t

theorem opens (h : Optimal d A (e::K)) : ¬ Linked K e.1 e.2 := by
  intro l
  apply h.drop_impossible
  intro i hi j hj P k
  apply h.network i hi j hj P
  intro f hf
  rcases List.mem_cons.mp hf with rfl|m
  · exact l P k
  · exact k _ m

variable [DecidableEq X]

theorem distinct (h : Optimal d A K) (he : e ∈ K) : e.1 ≠ e.2 := by
  intro eq
  apply (h.perm (List.perm_cons_erase he)).opens
  intro P _
  rw [eq]

theorem reverse_absent (h : Optimal d A K) (he : (x,y) ∈ K) : (y,x) ∉ K := by
  intro k
  have pm := List.perm_cons_erase he
  apply (h.perm pm).opens
  rcases List.mem_cons.mp (pm.mem_iff.mp k) with e|m
  · exact (h.distinct he (congrArg Prod.snd e)).elim
  · exact (linked_edge m).symm

theorem nodup (h : Optimal d A K) : K.Nodup := by
  apply List.nodup_iff_count_eq_one.mpr
  intro e he
  have pm := List.perm_cons_erase he
  have no : e ∉ K.erase e := fun m => (h.perm pm).opens (linked_edge m)
  rw [pm.count_eq e,List.count_cons_self,List.count_eq_zero_of_not_mem no]

theorem through_big (h : Optimal d A K) (hx : x ∈ nodes K) (out : x ∉ A) :
    3 ≤ (through x K).length := by
  by_contra! bad
  obtain ⟨L,n,w,t⟩ := h.network.shorten h.travel out hx (by omega)
  exact (not_le.mpr t) (h.few L n w)

end Optimal
end Oct.Marked
