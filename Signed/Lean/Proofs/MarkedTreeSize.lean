import MarkedOptimal
import BridgeMinimal

/-!
Essential positive edges force connectivity of all listed nodes.
A crossing exploration gives the exact tree size. The neighbourhood
cardinality counts incident edges in either orientation.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset
open scoped Classical
variable {X : Type*} {d : X → X → ℝ} {A : Finset X}
  {K : List (X × X)} {x y : X} {e : X × X}

namespace Optimal

theorem least (h : Optimal d A K) : Bridge.Rooted.Least d A K :=
  ⟨h.travel,h.network,h.cost.le⟩

variable [DecidableEq X]

theorem positive (h : Optimal d A K) (pos : ∀ x y, x ≠ y → 0 < d x y)
    (he : e ∈ K) : 0 < d e.1 e.2 := pos _ _ (h.distinct he)

theorem support (h : Optimal d A K) (pos : ∀ x y, x ≠ y → 0 < d x y)
    (hu : x ∈ nodes K) : ∃ t ∈ A, Linked K x t := by
  obtain ⟨e,he,m⟩ := mem_nodes.mp hu
  obtain ⟨t,ht,k⟩ := h.least.support he (h.positive pos he)
  refine ⟨t,ht,?_⟩
  rcases m with rfl|rfl
  · exact k
  · exact (linked_edge he).symm.trans k

theorem connected (h : Optimal d A K) (pos : ∀ x y, x ≠ y → 0 < d x y) :
    Network (nodes K) K := by
  intro x hx y hy
  obtain ⟨a,ha,r⟩ := h.support pos hx
  obtain ⟨b,hb,t⟩ := h.support pos hy
  exact r.trans ((h.network _ ha _ hb).trans t.symm)

theorem marks (h : Optimal d A K) (many : 2 ≤ A.card) : A ⊆ nodes K :=
  fun _ hx => mem_nodes.mpr (h.network.in_nodes many hx)

theorem size (h : Optimal d A K) (pos : ∀ x y, x ≠ y → 0 < d x y) (many : 2 ≤ A.card) :
    K.length + 1 = (nodes K).card := by
  obtain ⟨L,n,w,u⟩ := h.network.span h.travel many
  have small := h.few _ n w
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have reach : Reaches {a} (nodes K) K :=
    fun P start r z hz => (h.connected pos _ (h.marks many ha) _ hz P r).mp
      (start _ (mem_singleton_self _))
  obtain ⟨B,_,sub,_,_,ct⟩ := reach.advance h.travel (.point a)
  rw [card_singleton] at ct
  have bound := card_le_card sub
  omega

theorem nonempty (h : Optimal d A K) (pos : ∀ x y, x ≠ y → 0 < d x y) (many : 2 ≤ A.card) :
    0 < K.length := by
  have z := card_le_card (h.marks many)
  have b := h.size pos many
  omega

theorem degree (h : Optimal d A K) (x : X) :
    (neighbours K x).card = (through x K).length := by
  have nz : (through x K).Nodup := h.nodup.filter _
  rw [neighbours,card_image_of_injOn,List.toFinset_card_of_nodup nz]
  intro e he f hf eq
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  obtain ⟨e,hx⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
  obtain ⟨f,hy⟩ := List.mem_filter.mp (List.mem_toFinset.mp hf)
  have n1 := h.distinct e
  have n2 := h.distinct f
  have out := h.reverse_absent e
  have i := of_decide_eq_true hx
  have j := of_decide_eq_true hy
  simp only [inc,other] at i j eq n1 n2
  split_ifs at eq <;> grind

theorem branch (h : Optimal d A K) (hx : x ∈ nodes K) (out : x ∉ A) :
    3 ≤ (neighbours K x).card := by rw [h.degree];exact h.through_big hx out

end Optimal
end Oct.Marked
