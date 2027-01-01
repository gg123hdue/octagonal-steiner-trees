import OctLatticeOrder

/-!
The angular lifting begins on the exact panel occupied by the embedded arm.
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
    {a b : Option M} {j : J} {P : Pose T} {O : Vec}

def tip (i : Label D) : Ray V :=
  W.exitRay (leafKey T (W.home.symm i)) (leaf (W.home.symm i))

theorem tip_leg (h : Heads T j) (i : Label D) :
    ∃ z, U.Leg (asPoint D i) z (W.tip i) := by
  obtain ⟨R,eq,_,_,_⟩ := W.arc_of (h.across (W.home.symm i))
  have e : U.Leg (lift (leaf (W.home.symm i))) R.next (W.tip i) := by
    rw [tip,← eq]
    exact R.x
  refine ⟨R.next,?_⟩
  have ht := W.labels (W.home.symm i)
  rw [W.home.apply_symm_apply] at ht
  exact (congrArg (fun x => U.Leg x R.next (W.tip i)) ht).mp e

def tipFace (h : Heads T j) (i : Label D) : Face D :=
  ⟨(W.tip i).face,by obtain ⟨z,u⟩ := W.tip_leg h i; exact u.face⟩

variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]

theorem physical_tip (h : Heads T j)
    (align : ∀ i, U.dev (lift i) = P.physical O i) (ref : P.ref = U.chart.reversed)
    (i : Label D) :
    (W.tip i).v = reflect U.chart.reversed (leafVector (P.system h O W.home) i) := by
  rw [tip,W.starts (h.across _),align,align,← ref]
  simp only [Pose.physical,Function.comp_apply,← reflect_sub]
  rfl

theorem tip_entry (h : Heads T j)
    (align : ∀ i, U.dev (lift i) = P.physical O i) (ref : P.ref = U.chart.reversed)
    (i : Label D) :
    StartsIn p i (leafVector (P.system h O W.home) i) (W.tipFace h i) := by
  obtain ⟨x,hx⟩ := W.tip_leg h i
  obtain ⟨l,hl,e⟩ := hx.forward
  have mem : i.val ∈ (W.tip i).face := by
    by_contra hn
    have bad := hx.enter.2.1 i.val hn
    simp [asPoint,dirac] at bad
  refine ⟨x,l,mem,hx.leave,hl,?_⟩
  rw [U.dev_raw,U.dev_raw,develop_vertex,← reflect_sub,W.physical_tip h align ref,
    ← reflect_smul] at e
  exact (show Function.Injective (reflect U.chart.reversed) from
    Function.LeftInverse.injective (reflect_twice _)) e

theorem exit_at {e : M ⊕ J} {x : Node M J} {i : ℕ} (h : Heads T j)
    (align : ∀ i, U.dev (lift i) = P.physical O i) (ref : P.ref = U.chart.reversed)
    (eq : W.home a = U.rim.key i) (u : Across T e (leaf a) x) :
    W.exitRay e (leaf a) = U.arrow (P.system h O W.home) (W.tipFace h) i := by
  have t : W.exitRay e (leaf a) = W.tip (U.rim.key i) := by
    rw [tip,← eq,W.home.symm_apply_apply,u.key]
  rw [t,arrow,Rim.rayAt,← W.physical_tip h align ref]
  rfl

end Developed.Drawing

end
end Oct.Lattice
