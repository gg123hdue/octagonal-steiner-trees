import OctLatticeTrident
import BridgeGrid
import BridgeCorner

/-!
No alternating-path hypothesis remains. The actual embedded rods determine the whole oriented leaf order.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked
open Wind hiding count
open Bridge.Rooted

namespace Developed.Drawing
variable {V M J : Type} [DecidableEq V] {D : Complex V} {p : V → Plane}
    {U : Developed D p} {T : Topology M J} {lift : Node M J → Point D}
    {g : U.Lens} (W : Drawing g T lift)
    {a b c : Option M} {j : J} {P : Pose T} {O : Vec}

theorem only_root {X : Type} {x : X} {a b c : List X} (u : (x::((b++c)++a)).Nodup) :
    (x::a).Nodup ∧ (x::b).Nodup ∧ (x::c).Nodup ∧
    (∀ z ∈ x::a, z ∈ x::b → z=x) ∧
    (∀ z ∈ x::b, z ∈ x::c → z=x) ∧
    (∀ z ∈ x::c, z ∈ x::a → z=x) := by
  obtain ⟨m,h⟩ := List.nodup_cons.mp u
  obtain ⟨bc,ha,d⟩ := List.nodup_append.mp h
  obtain ⟨hb,hc,q⟩ := List.nodup_append.mp bc
  simp only [List.mem_append,not_or] at m
  refine ⟨List.nodup_cons.mpr ⟨m.2,ha⟩,List.nodup_cons.mpr ⟨m.1.1,hb⟩,
    List.nodup_cons.mpr ⟨m.1.2,hc⟩,?_,?_,?_⟩
  · intro z h g
    by_contra ne
    exact d z (List.mem_append_left _ ((List.mem_cons.mp g).resolve_left ne))
      z ((List.mem_cons.mp h).resolve_left ne) rfl
  · intro z h g
    by_contra ne
    exact q z ((List.mem_cons.mp h).resolve_left ne) z
      ((List.mem_cons.mp g).resolve_left ne) rfl
  · intro z h g
    by_contra ne
    exact d z (List.mem_append_right _ ((List.mem_cons.mp h).resolve_left ne))
      z ((List.mem_cons.mp g).resolve_left ne) rfl

theorem ordered_exits (align : ∀ i, U.dev (lift i) = P.physical O i)
    {e f : M ⊕ J} {x y : Node M J}
    (u : Across T e (joint j) x) (v : Across T f (joint j) y)
    (ccw : P.tag f = (P.tag e + 1)%3) :
    0 < det (W.exitRay e (joint j)).v (W.exitRay f (joint j)).v := by
  rw [W.starts u,W.starts v,align,align,align]
  exact P.physical_det O u v ccw

variable [Fintype M] [Fintype J]

theorem flowers (align : ∀ i, U.dev (lift i) = P.physical O i) :
    Tripods T P.ink (serial U W.home) := by
  intro e j u v w q a ha b hb c hc
  obtain ⟨la,lb,lc,⟨_,pa⟩,⟨_,pb⟩,⟨_,pc⟩,nd⟩ := q.trident ha hb hc
  obtain ⟨na,nb,nc,xab,xbc,xca⟩ := only_root nd
  obtain ⟨A,aa,_,ca,_⟩ := W.road pa na
  obtain ⟨B,bb,_,cb,_⟩ := W.road pb nb
  obtain ⟨C,cc,_,cd,_⟩ := W.road pc nc
  obtain ⟨_,ea⟩ := pa.start
  obtain ⟨_,eb⟩ := pb.start
  obtain ⟨_,ec⟩ := pc.start
  have ord : Cyclic T P.ink e u.key v.key := by
    cases q.left with
    | fork _ h _ _ => exact h
  have ab : 0 < det A.first.v B.first.v := by
    rw [aa,bb]
    exact W.ordered_exits align ea eb ord.1
  have bc : 0 < det B.first.v C.first.v := by
    rw [bb,cc]
    exact W.ordered_exits align eb ec ord.rotate.1
  have za : 0 < det C.first.v A.first.v := by
    rw [cc,aa]
    exact W.ordered_exits align ec ea ord.rotate.rotate.1
  exact ⟨_,W.branch A,W.branch B,W.branch C,
    W.inward A ca (from_root pa),W.inward B cb (from_root pb),W.inward C cd (from_root pc),
    W.branches_clear A B ca cb xab ab,W.branches_clear B C cb cd xbc bc,
    W.branches_clear C A cd ca xca za,W.branches_orient A B C ab bc za⟩

theorem order {l v : Limb M J} (align : ∀ i, U.dev (lift i) = P.physical O i)
    (h : Glued T P.ink l v) (head : ∃ r, l.marks++v.marks = a::r)
    (first : U.rim.key 1 = W.home a) :
    Bridge.Rooted.Ordered U W.home l v :=
  ordered_leaves U W.home h (W.flowers align) head first

end Developed.Drawing

end
end Oct.Lattice
