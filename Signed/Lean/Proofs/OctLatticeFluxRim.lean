import OctLatticeFluxFaces

/-!
All positive faces keep their orientation in the convex comparison polygon.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Classical
namespace Flux

variable {V : Type} [DecidableEq V] {D : Complex V} {p : V → Plane} (L : Listing D)

theorem Listing_exposed (reg : Regular D p) (stars : Stars D p) (o : L.Forward p)
    (a : V) (ha : a ∈ vertices D) :
    (∑ b ∈ vertices D, exposed D p L.index a b) =
      1 - (if a = L.key (count D) then 2 else 0) := by
  have hi := L.range a ha
  have first := o (L.index a) hi
  rw [L.atVertex _ ha] at first
  let i := L.index a
  have z : 0 < count D := by have := L.many; omega
  have top : ValidKey (count D) (count D) := ⟨z,le_rfl⟩
  have end_point : a = L.key (count D) ↔ L.index a = count D := by
    constructor
    · intro e; rw [e]; exact L.atKey _ top
    · intro e; rw [← e];exact (L.atVertex _ ha).symm
  rw [sum_eq_single_of_mem (L.key (Bridge.nextAt (count D) i)) (L.mem _)]
  · unfold i
    rw [exposed,ite_eq_left first,value,L.atKey _ hi.next]
    simp only [end_point,Bridge.nextAt]
    have := hi.1
    have := hi.2
    split_ifs <;> omega
  intro b _ ne
  apply ite_eq_right
  intro e
  obtain ⟨l,hl⟩ := stars a ha
  obtain ⟨k,hk⟩ := hl.head reg first
  obtain ⟨u,hu⟩ := hl.head reg e
  exact ne (List.cons.inj (hu.symm.trans hk)).1

theorem full (d : Polygon D) (reg : Regular D p) (o : L.Forward p) :
    weight D p L.index (vertices D) = D.card := by
  have inj (x : V) (hx : x ∈ vertices D) (y : V) (hy : y ∈ vertices D)
      (e : L.index x = L.index y) : x = y := by
    rw [← L.atVertex _ hx,e,L.atVertex _ hy]
  rw [cancel reg inj,sum_congr rfl (Listing_exposed L reg (ordered_stars d reg) o),
    sum_sub_distrib]
  simp [L.mem]
  have e := disk_count d
  unfold count at e
  omega

theorem ccw (d : Polygon D) (reg : Regular D p) (o : L.Forward p)
    {x y z : V} (h : Left D p x y z) :
    Around (L.index x) (L.index y) (L.index z) :=
  (bound reg (by rfl : vertices D ⊆ vertices D) L.index).2 (full L d reg o) _ _ _ h

end Flux

end
end Oct.Lattice
