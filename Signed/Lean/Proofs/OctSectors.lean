import OctTen
import OctSixInfo

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical


/-- Normalize on the original weak disk. -/
abbrev MarkedModel {M J V : Type} [DecidableEq V] [Fintype M] [Fintype J]
    {T : Mesh V} {A : Tree M J} {a : Option M ↪ V}
    {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}
    {m : Option M} {x : Node M J} {u : Limb M J} {P : Part T M}
    (f : Component A T a p s l Y m x u P) : Prop :=
  SixInfo P.tree T f.labels (P.focus a m p) s (P.weight⁻¹ • P.len) (P.align m Y)

def SectorRule : Prop :=
  ∀ {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
    {T : Mesh V} {A : Tree M J} {a : Option M ↪ V}
    {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}
    {m : Option M} {e : M ⊕ J} {j : J} {u v w : Limb M J} {P Q : Part T M},
    (p,(l,s),Y) ∈ completion A T a →
    1 ≤ Oct.alpha * plain T.faces (anchors T a) p → Shield T a p →
    ∀ z : SplitAt A (Equiv.refl Colour) T a p s l Y m e j u v w P Q,
    MarkedModel z.first → MarkedModel z.second → False

variable {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
    {T : Mesh V} {A : Tree M J} {a : Option M ↪ V}
    {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt}
    {m : Option M} {x : Node M J} {u : Limb M J} {P : Part T M}

theorem smaller_child (h : Frozen A T a p s l Y) (d : separated T p Y)
    (ih : ∀ n < Fintype.card M, NoCollision n) (f : Component A T a p s l Y m x u P) :
    MarkedModel f := by
  have g := f.normalize h d
  have k := f.many
  by_cases small : Fintype.card P.I ≤ 5
  · exact six_info g (by omega) small
  exact (ban (by omega) (ih _ f.smaller) g).elim

theorem SectorRule.induction (rule : SectorRule) (n : ℕ) : NoCollision n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M J V dv fv fm fj A T a p s l Y size entry level shield j m hit
    subst n
    have h : Frozen A T a p s l Y := completion_states entry
    have d := shield.distinct h
    obtain ⟨e,q,u,v,w,P,Q,z⟩ := h.split_at level d (Equiv.refl Colour) hit
    exact rule entry level shield z (smaller_child h d ih z.first) (smaller_child h d ih z.second)

theorem SectorRule.atomic (rule : SectorRule) : Lattice.Assembly.Atomic :=
  Lattice.Assembly.atomic_of_separation (fun n _ => rule.induction n)

end Oct.FixedType.Barrier