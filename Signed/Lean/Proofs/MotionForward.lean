import MotionGlue
import MotionCoverage
import Mathlib.Topology.Maps.Proper.Basic

/-! A continuous, label-preserving and development-preserving map from
the original mesh to the mesh of saturated chords. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion.Mesh

variable {V : Type} [DecidableEq V] [Fintype V] {T U : Mesh V} {n : ℕ}
  {p : V → XY} {hp : Positive T.faces (placement p)} {o : T.Cycle}
  {x : T.Pt} {y z : U.Pt} (R S : Room o U) (A : Atlas o n p hp U)

namespace Room

def Carries (x : T.Pt) (y : U.Pt) : Prop :=
  x ∈ R.body A ∧ y ∈ R.panelSet ∧ T.coords p x = U.coords p y

include A in
theorem same_face (hy : y ∈ R.panelSet) (hz : z ∈ R.panelSet)
    (e : U.coords p y = U.coords p z) : y = z :=
  U.tri_injective p R.triangle (R.sector A).nonzero hy hz e

theorem at_site {i : V} (h : R.Carries A (T.atLabel i) y) : y = U.atLabel i := by
  apply R.same_face A h.2.1 (dirac_mem ((R.label A i).mp h.1))
  rw [← h.2.2,T.at_coords,U.at_coords]

theorem agrees (h : R.Carries A x y) (k : S.Carries A x z) : y = z := by
  by_cases l : ∃ i, x = T.atLabel i
  · obtain ⟨i,rfl⟩ := l
    exact (R.at_site A h).trans (S.at_site A k).symm
  by_cases ne : R = S
  · subst S
    exact R.same_face A h.2.1 k.2.1 (h.2.2.symm.trans k.2.2)
  obtain ⟨i,j,lt,e,hi,hj,q⟩ := R.wall_of_border A (R.overlap S A h.1 k.1 ne)
  obtain ⟨si,sj⟩ := S.wall_vertices A k.1 (not_exists.mp l) (A.wall lt e) q
  obtain ⟨t,ht,hu,m⟩ := (A.wall lt e).ray.segment x q
  obtain ⟨v,u₁,u₂,d⟩ := U.shared p ht hu hi hj si sj
  have sy := R.same_face A h.2.1 u₁ ((h.2.2.symm.trans m).trans d.symm)
  have sz := S.same_face A k.2.1 u₂ ((k.2.2.symm.trans m).trans d.symm)
  exact sy.trans sz.symm

theorem closed : IsClosed {q : T.Pt × U.Pt | R.Carries A q.1 q.2} :=
  ((R.sector A).compact.isClosed.preimage continuous_fst).inter
    (((closed_panel R.face).preimage continuous_snd).inter
      (isClosed_eq ((T.coords_cont p).comp continuous_fst)
        ((U.coords_cont p).comp continuous_snd)))

end Room

namespace Atlas

def Match (x : T.Pt) (y : U.Pt) : Prop := ∃ R : Room o U, R.Carries A x y

theorem match_unique (a : A.Match x y) (b : A.Match x z) : y = z := by
  obtain ⟨R,h⟩ := a
  obtain ⟨S,k⟩ := b
  exact R.agrees S A h k

theorem match_closed : IsClosed {q : T.Pt × U.Pt | A.Match q.1 q.2} := by
  let : Finite (Room o U) := Finite.of_injective (fun R : Room o U => R.face) Room.face_inj
  have e : {q : T.Pt × U.Pt | A.Match q.1 q.2} =
      ⋃ R : Room o U, {q : T.Pt × U.Pt | R.Carries A q.1 q.2} := by
    ext q
    simp [Match]
  rw [e]
  exact isClosed_iUnion_of_finite (fun R => R.closed A)

variable {r : V} (fill : Fills (o.survey r n p hp).arcs 0 (Fintype.card V-1))

include fill in
theorem total (x : T.Pt) : ∃ y, A.Match x y := by
  obtain ⟨R,h⟩ := A.cover r fill x
  obtain ⟨y,u,e⟩ := (R.sector A).forward A.exactSides R.triangle h
  exact ⟨y,R,h,u,e.symm⟩

def forward (x : T.Pt) : U.Pt := (A.total fill x).choose

theorem sends (x : T.Pt) : A.Match x (A.forward fill x) := (A.total fill x).choose_spec

theorem forward_coords (x : T.Pt) :
    U.coords p (A.forward fill x) = T.coords p x := by
  obtain ⟨_,h⟩ := A.sends fill x
  exact h.2.2.symm

theorem forward_label (i : V) : A.forward fill (T.atLabel i) = U.atLabel i := by
  obtain ⟨R,h⟩ := A.sends fill (T.atLabel i)
  exact R.at_site A h

theorem forward_cont : Continuous (A.forward fill) := by
  apply continuous_of_isClosed_graph
  convert A.match_closed using 1
  ext q
  change A.forward fill q.1 = q.2 ↔ A.Match q.1 q.2
  exact ⟨fun e => e ▸ A.sends fill q.1,A.match_unique (A.sends fill q.1)⟩

theorem forward_surjective : Function.Surjective (A.forward fill) := by
  intro y
  obtain ⟨f,hf⟩ := panel_cover y
  obtain ⟨R,rfl⟩ := Room.exists_face o f
  obtain ⟨x,k,e⟩ := (R.sector A).backward A.exactSides R.triangle hf
  exact ⟨x,A.match_unique (A.sends fill x) ⟨R,k,hf,e⟩⟩

end Atlas
end Oct.Motion.Mesh
