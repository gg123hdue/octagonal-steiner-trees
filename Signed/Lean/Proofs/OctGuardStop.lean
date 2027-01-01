import OctGuardValue

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical


/-- It suffices to exclude a collision only in the closure of embedded
diagrams, and only with a positive value for the cyclic tests. -/
def NoCollision (n : ℕ) : Prop :=
  ∀ {M J V : Type} [DecidableEq V] [Fintype V] [Fintype M] [Fintype J]
    {A : Tree M J} {T : Mesh V} {a : Option M ↪ V} {p : V → XY}
    {s : ℝ} {l : M ⊕ J → ℝ} {Y : Node M J → T.Pt},
    Fintype.card M = n → (p,(l,s),Y) ∈ completion A T a →
    1 ≤ Oct.alpha * plain T.faces (anchors T a) p → Shield T a p →
    ∀ j i, ¬ touches T p Y i (joint j)

theorem through_ten {n : ℕ} (k : n ≤ 9) : NoCollision n := by
  intro M J V dv fv fm fj A T a p s l Y size entry level guard j i hit
  have f : Frozen A T a p s l Y := completion_states entry
  obtain ⟨e,q,u,v,w,P,Q,g⟩ :=
    f.split_at level (guard.distinct f) (Equiv.refl Colour) hit
  have count := g.large
  omega

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [Fintype J] [Fintype V]

theorem protected_of_guard (nc : NoCollision (Fintype.card M))
    (entry : (p,(l,s),Y) ∈ completion A T a)
    (high : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p)
    (shield : Shield T a p) : Separate A T a p s l Y := by
  have f : Frozen A T a p s l Y := completion_states entry
  have no := nc (A:=A) (T:=T) (a:=a) (p:=p) (s:=s) (l:=l) (Y:=Y)
    rfl entry high shield
  refine ⟨f.toFixed,f.lo,f.hi,f.nonneg,f.one,f.valid,high,?_,?_⟩
  · intro i j ne
    have z := shield.distinct f _ _ ne
    rwa [f.toFixed.placed,f.toFixed.placed] at z
  · intro j i
    rw [← f.toFixed.placed]
    exact lt_of_le_of_ne ((T.polygon.travel (dev p)).nn _ _) (Ne.symm (no j i))

end Oct.FixedType.Barrier