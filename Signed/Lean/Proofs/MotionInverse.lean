import MotionForward

/-! Gluing in the other direction. A point of the target lying on
multiple faces is either a common vertex or a point of a shared edge.
Its lift in one sector belongs to every corresponding sector. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {x z : T.Pt} {y : U.Pt} (R S : Room o U) (A : Atlas o n p hp U)

namespace Room

theorem reverse_site {i : V} (h : R.Carries A x (U.atLabel i)) : x = T.atLabel i := by
  have l : 0 < (U.atLabel i).val i := by change 0 < dirac i i; simp [dirac]
  have mem := (R.label A i).mpr (U.pos_mem (show U.atLabel i ∈ panel _ R.face from h.2.1) l)
  exact (R.sector A).injective A.exactSides h.1 mem (by rw [h.2.2,U.at_coords,T.at_coords])

theorem inverse_edge {i j : V} (h : R.Carries A x y) (lt : o.r i < o.r j) (e : U.shares i j)
    (hi : i ∈ R.face.val) (hj : j ∈ R.face.val) (hz : (A.wall lt e).zero x) :
    U.supported y i j := by
  obtain ⟨t,ht,hu,m⟩ := (A.wall lt e).ray.segment _ hz
  obtain ⟨v,hv,eq,d⟩ := U.blend p ht hu
    (show U.atLabel i ∈ panel U.faces R.face from dirac_mem hi)
    (show U.atLabel j ∈ panel U.faces R.face from dirac_mem hj)
  rw [U.at_coords,U.at_coords] at d
  have sy := R.same_face A h.2.1 hv ((h.2.2.symm.trans m).trans d.symm)
  intro k u w
  rw [sy,eq]
  simp [mix,atLabel,asPoint,dirac,u,w]

theorem inverse_inner (h : R.Carries A x y) (ys : y ∈ S.panelSet) (out : x ∉ R.border A) :
    R = S := by
  have k := ((R.sector A).region A.exactSides).strict h.1 out
  rw [h.2.2] at k
  obtain ⟨a,b,c⟩ := U.face_values p R.triangle (show y ∈ panel _ R.face from h.2.1)
    (R.sector A).nonzero
  have sub : R.face.val ⊆ S.face.val := by
    intro i hi
    apply U.pos_mem (show y ∈ panel _ S.face from ys)
    simp only [face,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (k 0).trans_eq a
    · exact (k 1).trans_eq b
    · exact (k 2).trans_eq c
  apply face_inj
  exact Subtype.ext (Finset.eq_of_subset_of_card_le sub
    (by rw [U.polygon.card _ R.face.property,U.polygon.card _ S.face.property]))

theorem pulls (h : R.Carries A x y) (ys : y ∈ S.panelSet) : x ∈ S.body A := by
  by_cases lab : ∃ i, y = U.atLabel i
  · obtain ⟨i,rfl⟩ := lab
    have u : 0 < (U.atLabel i).val i := by change 0 < dirac i i;simp [dirac]
    rw [R.reverse_site A h]
    exact (S.label A i).mpr (U.pos_mem (show U.atLabel i ∈ panel _ S.face from ys) u)
  by_cases border : x ∈ R.border A
  · obtain ⟨i,j,lt,e,hi,hj,hz⟩ := R.wall_of_border A border
    have pos := nonzero_ends (R.inverse_edge A h lt e hi hj hz)
      (not_exists.mp lab i) (not_exists.mp lab j)
    have mem : y ∈ panel U.faces S.face := ys
    exact S.wall_in_body A lt e (U.pos_mem mem pos.1) (U.pos_mem mem pos.2) hz
  exact (R.inverse_inner S A h ys border) ▸ h.1

end Room

namespace Atlas

theorem inverse_unique (a : A.Match x y) (b : A.Match z y) : x = z := by
  obtain ⟨R,h⟩ := a
  obtain ⟨S,k⟩ := b
  exact (S.sector A).injective A.exactSides (R.pulls S A h k.2.1) k.1 (h.2.2.trans k.2.2.symm)

variable {r : V} (fill : Fills (o.survey r n p hp).arcs 0 (Fintype.card V-1))

theorem forward_injective : Function.Injective (A.forward fill) := by
  intro x z e
  have h := A.sends fill x
  rw [e] at h
  exact A.inverse_unique h (A.sends fill z)

def homeo : T.Pt ≃ₜ U.Pt := by
  let e := Equiv.ofBijective (A.forward fill) ⟨A.forward_injective fill,A.forward_surjective fill⟩
  exact e.toHomeomorphOfContinuousClosed (A.forward_cont fill)
    ((A.forward_cont fill).isClosedMap)

theorem homeo_coords (x : T.Pt) : U.coords p (A.homeo fill x) = T.coords p x :=
  A.forward_coords fill x

theorem inverse_coords (y : U.Pt) : T.coords p ((A.homeo fill).symm y) = U.coords p y := by
  rw [← A.homeo_coords fill,Homeomorph.apply_symm_apply]

end Atlas
end Oct.Motion.Mesh
