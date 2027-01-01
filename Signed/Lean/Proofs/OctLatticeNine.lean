import OctLatticeSixSites
import OctLatticeGap
import MotionEuler

/-!
The six-site distance table and the polygon edge count force all nine model contacts.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Contact
open Model

def pairs : List (Finset Plane) :=
  [{p₀,p₁},{p₀,p₂},{p₁,p₂},{p₁,p₃},{p₂,p₃},{p₂,p₄},{p₃,p₄},{p₃,p₅},{p₄,p₅}]

def nine := pairs.toFinset

theorem count : nine.card ≤ 9 := List.toFinset_card_le pairs

theorem model {x y : Plane} (hx : x ∈ Six.terminals) (hy : y ∈ Six.terminals)
    (h : dist x y = 1) : ({x,y} : Finset Plane) ∈ nine := by
  rw [← check_terminals] at hx hy
  simp only [six,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · simp at h
  · simp [nine,pairs]
  · simp [nine,pairs]
  · rw [d03] at h
    linarith only [h,u_pos,r_lo]
  · rw [d04] at h
    linarith only [h,u_pos,r_lo]
  · rw [d05] at h
    linarith only [h,u_pos,r_lo]
  · rw [pair_comm]; simp [nine,pairs]
  · simp at h
  · simp [nine,pairs]
  · simp [nine,pairs]
  · rw [d14] at h
    linarith only [h,u_pos,r_lo]
  · rw [d15] at h
    linarith only [h,u_pos,r_lo]
  · rw [pair_comm]; simp [nine,pairs]
  · rw [pair_comm]; simp [nine,pairs]
  · simp at h
  · simp [nine,pairs]
  · simp [nine,pairs]
  · rw [d25] at h
    linarith only [h,u_pos,r_lo]
  · rw [dist_comm,d03] at h
    linarith only [h,u_pos,r_lo]
  · rw [pair_comm]; simp [nine,pairs]
  · rw [pair_comm]; simp [nine,pairs]
  · simp at h
  · simp [nine,pairs]
  · simp [nine,pairs]
  · rw [dist_comm,d04] at h
    linarith only [h,u_pos,r_lo]
  · rw [dist_comm,d14] at h
    linarith only [h,u_pos,r_lo]
  · rw [pair_comm]; simp [nine,pairs]
  · rw [pair_comm]; simp [nine,pairs]
  · simp at h
  · simp [nine,pairs]
  · rw [dist_comm,d05] at h
    linarith only [h,u_pos,r_lo]
  · rw [dist_comm,d15] at h
    linarith only [h,u_pos,r_lo]
  · rw [dist_comm,d25] at h
    linarith only [h,u_pos,r_lo]
  · rw [pair_comm]; simp [nine,pairs]
  · rw [pair_comm]; simp [nine,pairs]
  · simp at h

open Motion.Number (allEdges count_edges mem_edges pair_edge)
variable {V : Type} [DecidableEq V] [Fintype V] {D : Complex V}
    {f p : V → Plane}

theorem complete (poly : Polygon D) (full : ∀ i, i ∈ vertices D)
    (unit : UnitMesh D p) (size : Fintype.card V = 6)
    (onto : univ.image f = Six.terminals)
    (matchdist : ∀ i j, dist (f i) (f j) = dist (p i) (p j)) :
    Function.Injective f ∧ (allEdges D).image (fun e => e.image f) = nine := by
  have order : (univ : Finset V).card = 6 := by rw [card_univ,size]
  have inj : Function.Injective f := by
    have a := card_image_iff.mp (show (univ.image f).card = (univ : Finset V).card by
      rw [onto,Six.card,order])
    exact fun _ _ h => a (mem_univ _) (mem_univ _) h
  have v : vertices D = univ := eq_univ_of_forall full
  have n := count_edges poly
  rw [v,order] at n
  have inSet (x : V) : f x ∈ Six.terminals := by
    rw [← onto]
    exact mem_image_of_mem _ (mem_univ _)
  refine ⟨inj,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp (mem_edges.mp hu).1
    rw [image_insert,image_singleton]
    exact model (inSet x) (inSet y)
      ((matchdist _ _).trans (unit.unit x y ⟨d,(pair_edge d).mp hu⟩))
  rw [card_image_of_injective _ (image_injective inj)]
  exact count.trans (by omega)


theorem side (poly : Polygon D) (full : ∀ i, i ∈ vertices D)
    (unit : UnitMesh D p) (size : Fintype.card V = 6)
    (onto : univ.image f = Six.terminals)
    (matchdist : ∀ i j, dist (f i) (f j) = dist (p i) (p j)) (x y : V)
    (close : dist (p x) (p y) = 1) : Side D x y := by
  obtain ⟨inj,h⟩ := complete poly full unit size onto matchdist
  have inSet (x : V) : f x ∈ Six.terminals := by
    rw [← onto]
    exact mem_image_of_mem _ (mem_univ _)
  have e := model (inSet x) (inSet y) ((matchdist _ _).trans close)
  rw [← h] at e
  obtain ⟨q,hq,eq⟩ := mem_image.mp e
  have m : q = {x,y} := image_injective inj (by rw [image_insert,image_singleton];exact eq)
  subst q
  have n : x ≠ y := by rintro rfl; simp at close
  exact ⟨n,(pair_edge n).mp hq⟩

end Contact



end Assembly

end
end Oct.Lattice
