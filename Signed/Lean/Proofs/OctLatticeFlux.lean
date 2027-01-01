import OctLatticeFanSum
import OctLatticeParabola

/-!
Directed edge cancellation on a triangulated polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Classical

namespace Flux
variable {V : Type} [DecidableEq V] {D B : Complex V} {p : V → Plane}
    {x y z : V} {U : Finset V} {n : V → ℕ}

def value (n : V → ℕ) (a b : V) : ℤ := if n a < n b then 1 else -1

def edge (D : Complex V) (p : V → Plane) (n : V → ℕ) (a b : V) : ℤ :=
  if ∃ c, Left D p a b c then value n a b else 0

def exposed (D : Complex V) (p : V → Plane) (n : V → ℕ) (a b : V) : ℤ :=
  if Exposed D p a b then value n a b else 0

def weight (D : Complex V) (p : V → Plane) (n : V → ℕ) (U : Finset V) :=
  ∑ a ∈ U, ∑ b ∈ U, edge D p n a b

theorem symm (reg : Regular D p)
    (inj : ∀ i ∈ vertices D, ∀ j ∈ vertices D, n i = n j → i = j)
    (a b : V) :
    edge D p n a b + edge D p n b a = exposed D p n a b + exposed D p n b a := by
  unfold edge exposed Exposed
  by_cases h : ∃ c, Left D p a b c
  · by_cases k : ∃ c, Left D p b a c
    · obtain ⟨c,hc⟩ := h
      have h : ∃ c, Left D p a b c := ⟨_,hc⟩
      have f := reg.side hc
      have ne : n a ≠ n b := fun e => f.1 (inj a f.src b f.rev.src e)
      simp [h,k,value]
      split_ifs <;> omega
    · simp [h,k]
  · simp [h]

theorem cancel (reg : Regular D p)
    (inj : ∀ i ∈ vertices D, ∀ j ∈ vertices D, n i = n j → i = j) :
    weight D p n U = ∑ a ∈ U, ∑ b ∈ U, exposed D p n a b := by
  have h : (∑ a ∈ U, ∑ b ∈ U, (edge D p n a b + edge D p n b a)) =
      ∑ a ∈ U, ∑ b ∈ U, (exposed D p n a b + exposed D p n b a) :=
    sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => symm reg inj a b))
  simp only [sum_add_distrib] at h
  rw [sum_comm (f:=fun a b => edge D p n b a),sum_comm (f:=fun a b => exposed D p n b a)] at h
  unfold weight
  omega

theorem add (reg : Regular (D ∪ B) p) (dis : Disjoint D B) (n : V → ℕ) (U : Finset V) :
    weight (D ∪ B) p n U = weight D p n U + weight B p n U := by
  unfold weight
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun b _ => ?_)
  unfold edge
  have split : (∃ c, Left (D ∪ B) p a b c) ↔
      (∃ c, Left D p a b c) ∨ (∃ c, Left B p a b c) := by
    simp only [left_union,exists_or]
  simp only [split]
  by_cases h : ∃ c, Left D p a b c
  · have hn : ¬∃ c, Left B p a b c := by
      obtain ⟨c,hc⟩ := h
      rintro ⟨d,hd⟩
      have eq := reg.unique (hc.extend subset_union_left) (hd.extend subset_union_right)
      subst d
      exact disjoint_left.mp dis hc.1 hd.1
    simp [h,hn]
  simp [h]

end Flux

end
end Oct.Lattice
