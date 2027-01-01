import OctGaugeBest
import OctFlipNear
import MarkedLeanerFinal
import MotionTiltWeak

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [DecidableEq M] [Fintype J] {D : Gauge M} {k : ℕ} {d : ℝ}

/-- The geometric deletion assertion for one fixed combinatorial tree. -/
def Tidy (A : Tree M J) : Prop :=
  ∀ {R : Type} [DecidableEq R] [Fintype R]
    {U : Mesh R} {b : Option M ↪ R} {q : R → XY} {s : ℝ} {l : M ⊕ J → ℝ}
    {Z : Node M J → U.Pt}, Frozen A U b q s l Z →
    1 ≤ Oct.alpha * plain U.faces (anchors U b) q → ¬ Leaner A U b q s l →
    ∃ E : Mesh R, FlipRun q U.faces E.faces ∧ Positive E.faces (dev q) ∧
      ∀ i, Lattice.sqLen (q i) < 4

open Filter
open scoped _root_.Topology

omit [DecidableEq M] in
theorem tidy_of_small (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5) :
    Tidy A := by
  intro _ _ _ T a p s l Y f h no
  obtain ⟨U,Z,r,_,_,pos,cap⟩ := leaner_final many small f h no
  exact ⟨U,r,pos,cap⟩

omit [DecidableEq M] in
theorem Gauge.compatible [Fintype V] (D : Gauge M) (a : Option M ↪ V) :
    Compatible (D.reward a) := by
  intro T U x h
  have e := thread_base (T:=T) (U:=U) h
  cases D with
  | linear L => exact ⟨rfl,fun _ => rfl⟩
  | intrinsic i j =>
    have g := congrFun (congrFun e (a i)) (a j)
    exact ⟨g,fun _ => g⟩
  | threshold i j =>
    refine ⟨congrArg (fun C => bottle C (a i) (a j)) e,fun n => ?_⟩
    exact congrArg (fun C => bottle C (a i) (a j)) (thread_delta (T:=T) (U:=U) h n)

theorem Best.good (h : Best A D k d) (tidy : Tidy A) :
    ∀ T ∈ (Set.univ : Set (Mesh (Space M k))),
      ∀ w ∈ states A T (marks M k),
      Oct.alpha * price (base T w.1) (marked M (Fin k)) = 1 →
      (D.reward (marks M k) T).goal w.1 = d →
      ∃ U ∈ (Set.univ : Set (Mesh (Space M k))),
        Positive U.faces (dev w.1) ∧ (∀ i, Lattice.sqLen (w.1 i) < 4) ∧
          (∀ᶠ q in 𝓝 w.1, Valid T.faces (dev q) → Thread T.faces U.faces q) := by
  intro T _ w f eq score
  have size : Fintype.card (Space M k) = Fintype.card M + 1 + k := by
    simp [Space,Labels,Fintype.card_sum,Fintype.card_option]
  rw [D.goal] at score
  rw [←plain_eq] at eq
  obtain ⟨U,r,pos,cap⟩ := tidy (mem_states.mp f) eq.ge (h.minimal size score)
  exact ⟨U,Set.mem_univ _,pos,cap,r.nearby.mono fun _ z v => (z v).2⟩

abbrev factor (M : Type) [Fintype M] := Oct.alpha * (Fintype.card M : ℝ)

/-- A normalized witness whose rescaling is a unit mesh. -/
def Perfect (A : Tree M J) (T : Mesh V) (a : Option M ↪ V) (p : V → XY) : Prop :=
  Positive T.faces (dev p) ∧ Lattice.UnitMesh T.faces (dev (factor M • p)) ∧
    Positive T.faces (dev (factor M • p)) ∧
    1 ≤ Oct.alpha * plain T.faces (anchors T a) p ∧
    ∃ s l Y, (s = 0 ∨ s = 1) ∧ Frozen A T a p s l Y

theorem Best.perfect (h : Best A D k d) (tidy : Tidy A) (support : D.Supports A)
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5) :
    IsEmpty (Fin k) ∧ ∃ (U : Mesh (Space M k)) (q : Space M k → XY),
      Perfect A U (marks M k) q ∧ D.value U (marks M k) q = d := by
  obtain ⟨T,_,p,hp,w,empty,U,t,l,Y,pure,fr,pos,same,unit,upos⟩ :=
    unit_maximum_retile A (D.reward (marks M k)) d many small (D.compatible _)
      h.here h.upper (h.good tidy)
      (fun T _ => support k T)
  refine ⟨empty,U,p,⟨pos,unit,upos,?_,t,l,Y,pure,fr⟩,?_⟩
  · unfold anchors
    rw [plain_eq,same]
    exact (show Oct.alpha * price (base T p) (marked M (Fin k)) = 1 from hp.2).ge
  · rw [D.goal] at w
    cases D <;> simp only [Gauge.value,same] at * <;> exact w

theorem improve [Fintype V] (tidy : Tidy A) (support : D.Supports A)
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y)
    (h : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p) :
    ∃ (U : Mesh (Space M 0)) (q : Space M 0 → XY),
      Perfect A U (marks M 0) q ∧ D.value T a p ≤ D.value U (marks M 0) q := by
  obtain ⟨k,d,b,ge,_⟩ := best D f h
  obtain ⟨empty,U,q,r,eq⟩ := b.perfect tidy support many small
  have e : k = 0 := by
    by_contra hk
    exact empty.false ⟨0,by omega⟩
  subst k
  exact ⟨U,q,r,ge.trans_eq eq.symm⟩

end Oct.FixedType
