import OctLatticeSectorFrame

/-!
Transport both model contacts to actual leaf labels at the named root.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

namespace Sector

open Bridge.Rooted
open Motion (Tree ray)

variable {M J : Type} [Fintype M] [Fintype J] {A : Tree M J}
    {t : ℝ} {l : M ⊕ J → ℝ} {F : V → V}

def Sites (A : Tree M J) (t : ℝ) (l : M ⊕ J → ℝ) (x : V) :=
  ∃ i : Option M, A.nodePoint t l (leaf i) = x

theorem Alignment.map_site (z : Alignment A t l F) (x : V)
    (h : nearTip (z.names.index none) x) : seen F (Sites A t l) (z.back x) := by
  obtain ⟨j,b,rfl⟩ := h
  obtain ⟨i,rfl⟩ := z.names.index.surjective j
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ((z.names.tip _).mp b)
  exact ⟨_,⟨u,rfl⟩,by
    rw [z.names.point,z.names.point,z.points,Tree.nodePoint,sub_zero]⟩

omit [Fintype M] [Fintype J] in
theorem start_parent (A : Tree M J) : A.parent (A.outgoing none) = none := by
  simp [Tree.parent]

theorem Alignment.scale (z : Alignment A t l F) (g : Rigid A (A.nodePoint t l))
    (pos : ∀ e, 0 < l e) (e : M ⊕ J) :
    Skeleton.bill (z.names.index (A.parent e)) (z.names.index (some e)) = l e := by
  rw [Skeleton.bill_symm,Skeleton.cost_eq (rigid_pure g).1 g pos]
  simp only [Skeleton.bill,Skeleton.cost,z.names.centre,z.names.tip]

def start (A : Tree M J) (t : ℝ) :=
  A.sgn (A.outgoing none) • ray t (A.colour (A.outgoing none))

theorem Alignment.direction (z : Alignment A t l F) (g : Rigid A (A.nodePoint t l))
    (pos : ∀ e, 0 < l e) (m : Move F) :
    ∃ x, Local (nearTip (z.names.index none)) x ∧ z.back x = F (start A t) := by
  let e := A.outgoing none
  have r : A.parent e = none := start_parent A
  have tip := (z.names.tip none).mpr (List.mem_map.mpr
    ⟨none,mem_toList.mpr (mem_univ _),rfl⟩)
  have y := Skeleton.edge A e
  rw [r] at y
  have d := (z.names.edge _ _).mpr (show Skeleton.Next A none (some e) from y.symm)
  obtain ⟨x,h,w⟩ := root tip d
  have a := z.scale g pos e
  rw [r] at a
  rw [a,z.names.point,z.names.point] at h
  have k := z.points (some e) (A.parent e)
  rw [A.difference,r,h,z.move.scalar] at k
  change l e • z.back x = F ((A.sgn e * l e) • ray t (A.colour e)) at k
  rw [mul_comm, mul_smul,m.scalar] at k
  refine ⟨x,w,?_⟩
  have p := congrArg (fun v : V => (l e)⁻¹ • v) k
  simpa only [inv_smul_smul₀ (pos e).ne',start,e] using p

theorem canonical (g : Rigid A (A.nodePoint t l)) (pos : ∀ e, 0 < l e)
    (m : Move F) (orient : ∀ i, F (A.sgn (A.outgoing none) • ray t i) = shape t i) :
    Pattern (seen F (Sites A t l)) (F (start A t)) := by
  obtain ⟨z⟩ := align_exists g m
  obtain ⟨x,w,e⟩ := z.direction g pos m
  have v := z.vertical g m (A.sgn_ne_zero _) orient
  rw [← e]
  refine w.align z.move v ?_ z.map_site
  rw [e,start,orient]
  exact allowed _ _

omit [Fintype M] [Fintype J] in
theorem label {x : V} (h : Sites A t l x) (n : N x = 1) :
    ∃ i : M, A.leaf t l i = x := by
  obtain ⟨_|i,rfl⟩ := h
  · change N 0 = 1 at n
    simp at n
  exact ⟨i,rfl⟩

end Sector

end Assembly

end
end Oct.Lattice
