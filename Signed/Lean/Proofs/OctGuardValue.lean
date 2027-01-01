import OctContactSix
import MotionGuardCompatible
import MotionTiltCompletionRetile
import BridgeCutScale
import MarkedPledge

/-! Separation of marked fibres at a fixed signed tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType.Barrier
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [Fintype J] [Fintype V] {k : ℕ}

def rim (T : Mesh V) (a : Option M ↪ V) : T.Cycle :=
  (T.cycle_from (a none)).choose

omit [Fintype M] in
theorem rim_sides (T : Mesh V) (a : Option M ↪ V) :
    T.ExactSides (rim T a) :=
  (T.cycle_from (a none)).choose_spec.2

def Shield (T : Mesh V) (a : Option M ↪ V) (p : V → XY) : Prop :=
  ∀ i j, Guard.Test (endsAt a) (rim T a).r i j → 0 < bottle (base T p) i j

theorem Shield.all (h : Shield T a p) (c : T.Cycle) (ex : T.ExactSides c)
    (i j : V) (m : Guard.Test (endsAt a) c.r i j) : 0 < bottle (base T p) i j := by
  apply h
  have t := Guard.mem_tests.mpr m
  have same : KeepsBoundary T.faces T.faces := by
    exact ⟨rfl,fun _ _ w => w⟩
  rw [Guard.same_tests (endsAt a) same (rim_sides T a) ex] at t
  exact Guard.mem_tests.mp t

theorem Shield.distinct (c : Shield T a p) (f : Frozen A T a p s l Y) :
    separated T p Y := by
  intro i j ne
  rw [f.toFixed.placed,f.toFixed.placed]
  have mark (i : Option M) : a i ∈ endsAt a :=
    mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have d := c _ _ ⟨mark i,a.injective.ne ne,Or.inl (mark j)⟩
  exact d.trans_le (bottle_edge ((T.polygon.travel (dev p)).nn _ _))

variable [DecidableEq M]

theorem card (many : 6 ≤ Fintype.card M) (k : ℕ) : 1 < (marked M (Fin k)).card := by
  have e : Function.Injective (Sum.inl : Option M → Space M k) := Sum.inl_injective
  rw [marked,card_image_of_injective _ e,card_univ,Fintype.card_option]
  omega

def reward (many : 6 ≤ Fintype.card M) (k : ℕ) (T : Mesh (Space M k)) : Reward T :=
  Reward.guard T (marked M (Fin k)) (card many k) (rim T (marks M k))

theorem reward_ok (many : 6 ≤ Fintype.card M) (k : ℕ) :
    Compatible (reward many k) :=
  guard_compatible (marked M (Fin k)) (card many k) (fun T => rim T (marks M k))
    (fun T => rim_sides T (marks M k))

variable {T₀ : Mesh (Space M k)} {p₀ : Space M k → XY}

theorem reward_pos (many : 6 ≤ Fintype.card M) (h : Positive T₀.faces (dev p₀)) :
    0 < (reward many k T₀).goal p₀ :=
  Reward.guard_pos T₀ h (Guard.nonempty (card many k) (rim T₀ (marks M k)).r)

theorem guarded {many : 6 ≤ Fintype.card M} (h : 0 < (reward many k T₀).goal p₀) :
    Shield T₀ (marks M k) p₀ := by
  intro i j hi
  exact h.trans_le (least_le (h:=Guard.nonempty (card many k) (rim T₀ (marks M k)).r) (bottle (base T₀ p₀)) (i,j) (Guard.mem_tests.mpr hi))

end Oct.FixedType.Barrier