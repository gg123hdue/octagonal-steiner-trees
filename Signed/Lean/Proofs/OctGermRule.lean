import OctGermContradiction

/-! A single small test chord at every guarded pivot gives the
induction step, with no bound on the size of the signed tree. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Oct.FixedType.Barrier
open Marked Motion Bridge.Rooted Extremal Arbor
open Lattice.Assembly.Sector
open scoped Classical

def Patched : Prop :=
  ∀ {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
    {T : Mesh V} {A : Tree M J} {a : Option M ↪ V}
    {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}
    {m : Option M} {e : M ⊕ J} {j : J} {u v w : Limb M J},
    (p,(l,s),Y) ∈ completion A T a →
    1 ≤ Oct.alpha * plain T.faces (anchors T a) p → Shield T a p →
    Pivot A (Equiv.refl Colour) (touches T p Y m) m e j u v w →
    Nonempty (SectorPatch A T p s l Y j u v)

theorem Patched.rule (d : Patched) : SectorRule := by
  intro M J V dv fv fm fj A T a p t l g m e j u v w P Q entry level shield s f k
  have h : Frozen T A a p t l g := completion_states entry
  obtain ⟨b⟩ := d entry level shield s.toPivot
  exact reject h (shield.distinct h) s f k b

end Oct.FixedType.Barrier
