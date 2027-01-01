import OctLatticeDivide

/-!
Splitting and reassembling exact plane sets, with equality tested by their actual cross distances.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

variable {s l r : Finset Plane} {v : Plane}

theorem network_minimum (s : Finset Plane) :
    ∃ K, Network s K ∧ weight dist K = steiner dist s := by
  obtain ⟨K,h⟩ := optimum s
  exact ⟨K,h.network,h.cost⟩

theorem Divide.join {K L : List (Plane × Plane)} (d : Divide s l r v)
    (h : Network l K) (g : Network r L) : Network s (K++L) := by
  have path (z : Plane) (hz : z ∈ s) : Linked (K++L) z v := by
    rcases d.either hz with hl|hr
    · exact (h _ hl _ d.both.1).mono (fun _ he => List.mem_append_left _ he)
    exact (g _ hr _ d.both.2).mono (fun _ he => List.mem_append_right _ he)
  exact fun _ hx _ hy => (path _ hx).trans (path _ hy).symm

theorem Divide.network_cost (d : Divide s l r v) :
    steiner dist s ≤ steiner dist l + steiner dist r := by
  obtain ⟨K,h,m⟩ := network_minimum l
  obtain ⟨L,g,n⟩ := network_minimum r
  have w := steiner_le travel (d.join h g)
  rwa [weight_append,m,n] at w

theorem Divide.sufficient (d : Divide s l r v) (c : Compatible l r v)
    (a : Exact l) (b : Exact r) : Exact s := by
  unfold Exact at *
  have w := d.network_cost
  rw [a,b,← mul_add,← d.cost c] at w
  exact le_antisymm w (bound s)

theorem Divide.necessary (d : Divide s l r v) (e : Exact s)
    (cheap : steiner dist l + steiner dist r ≤ steiner dist s) :
    Compatible l r v ∧ Exact l ∧ Exact r := by
  unfold Exact at *
  have eq : terminalPrice s = terminalPrice l + terminalPrice r := by
    refine le_antisymm d.subadditive (le_of_mul_le_mul_left ?_ alpha_pos)
    rw [mul_add,← e]
    exact (add_le_add (bound l) (bound r)).trans cheap
  rw [eq,mul_add] at e
  exact ⟨d.compatible eq,by linarith only [e,cheap,bound l,bound r],
    by linarith only [e,cheap,bound l,bound r]⟩

theorem decomposition (e : Exact s) (cut : ¬ Uncut s) :
    ∃ (l r : Finset Plane) (v : Plane), Divide s l r v ∧ Compatible l r v ∧
      Exact l ∧ Exact r := by
  unfold Uncut Extremal.Uncut at cut
  push Not at cut
  obtain ⟨i,L,R,d,low⟩ := cut
  let f := (Subtype.val : ↥s → Plane)
  have x : L ∪ R = univ := d.join.trans (insert_eq_of_mem (mem_univ _))
  have pair : Divide s (L.image f) (R.image f) i.val := by
    constructor
    · rw [← image_union,x]
      exact original_sites s
    · rw [← image_inter _ _ Subtype.val_injective,d.joint,image_singleton]
    · rw [card_image_of_injective _ Subtype.val_injective]
      exact d.two_left
    · rw [card_image_of_injective _ Subtype.val_injective]
      exact d.two_right
  rw [original_sites] at low
  exact ⟨_,_,_,pair,pair.necessary e low⟩

end Assembly

end
end Oct.Lattice
