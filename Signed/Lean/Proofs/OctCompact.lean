import OctContinuity
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical

variable {X : Type*} [TopologicalSpace X] {I : Sort*}

private theorem cl_and {A B : X → Prop}
    (a : IsClosed {x | A x}) (b : IsClosed {x | B x}) :
    IsClosed {x | A x ∧ B x} := a.inter b

private theorem cl_const {P : Prop} : IsClosed {_x : X | P} := by
  by_cases h : P <;> simp [h]

private theorem cl_all {A : X → I → Prop}
    (a : ∀ i, IsClosed {x | A x i}) : IsClosed {x | ∀ i, A x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter a

private theorem cl_ex [Finite I] {A : X → I → Prop}
    (a : ∀ i, IsClosed {x | A x i}) : IsClosed {x | ∃ i, A x i} := by
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite a

variable {V : Type*} [DecidableEq V] [Fintype V] {D : Complex V}

theorem cycle_closed (a : Finset V) (L : Finset (V × V)) :
    IsClosed {x : V → Vec | Marked.Cycle (dev x) a L} := by
  unfold Marked.Cycle
  refine cl_ex fun i => cl_ex fun j => cl_ex fun k =>
    cl_and cl_const (cl_and cl_const (isClosed_le continuous_const ?_))
  simp only [turn,Lattice.det,dev,Prod.fst_sub,Prod.snd_sub]
  fun_prop

theorem oriented_closed (D : Complex V) (O : Finset V → Finset (V × V)) :
    IsClosed {x : V → Vec | Orientation D (dev x) O} := by
  have he : {x : V → Vec | Orientation D (dev x) O} =
      {x | (∀ a ∈ D, Marked.Cycle (dev x) a (O a)) ∧
        (∀ a ∈ D, ∀ b ∈ D, a ≠ b → Disjoint (O a) (O b))} := by
    ext x
    exact ⟨fun h => ⟨h.order,h.separate⟩,fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  exact cl_and (cl_all fun a => cl_all fun _ => cycle_closed a (O a)) cl_const

theorem valid_closed (D : Complex V) : IsClosed {x : V → Vec | Valid D (dev x)} := by
  unfold Valid
  exact cl_ex (oriented_closed D)

def energy (x : V → Vec) := ∑ i : V, ((x i).1^2 + (x i).2^2)

omit [DecidableEq V] in
theorem energy_cont : Continuous (energy (V:=V)) := by
  unfold energy
  fun_prop

def feasible (D : Complex V) (s : Finset (Label D)) (o : Label D) : Set (V → Vec) :=
  ((closedBall 0 2 ∩ {x | Valid D (dev x)}) ∩ {x | cost D s x ≤ 1}) ∩
    {x | x o.val = 0}

theorem feasible_compact (h : Polygon D) (s : Finset (Label D)) (o : Label D) :
    IsCompact (feasible D s o) :=
  (((isCompact_closedBall 0 2).inter_right (valid_closed D)).inter_right
    (isClosed_le (cost_cont h s) continuous_const)).inter_right
      (isClosed_eq (continuous_apply _) continuous_const)

def trial (D : Complex V) (s : Finset (Label D)) (n : ℕ) (x : V → Vec) :=
  (alpha * charge D s n x, energy x)

theorem trial_cont (h : Polygon D) (s : Finset (Label D)) (n : ℕ) :
    Continuous (trial D s n) :=
  (continuous_const.mul (charge_cont h s n)).prodMk energy_cont

def legit (D : Complex V) (s : Finset (Label D)) (o : Label D) (m : ℕ) : Prop :=
  Polygon D ∧ vertices D = univ ∧ s.card=m ∧ o ∈ s

def scores (V : Type*) [DecidableEq V] [Fintype V] (m n : ℕ) : Set Vec :=
  ⋃ (D : Complex V) (s : Finset (Label D)) (o : Label D) (_ : legit D s o m),
    trial D s n '' feasible D s o

theorem scores_compact (m n : ℕ) : IsCompact (scores V m n) := by
  refine isCompact_iUnion fun D => isCompact_iUnion fun s => isCompact_iUnion fun o =>
    isCompact_iUnion fun h => ?_
  exact (feasible_compact h.1 s o).image (trial_cont h.1 s n)

theorem mem_scores {m n : ℕ} {u : Vec} :
    u ∈ scores V m n ↔ ∃ (D : Complex V) (s : Finset (Label D)) (o : Label D),
      legit D s o m ∧ ∃ x ∈ feasible D s o, trial D s n x=u := by
  simp only [scores,Set.mem_iUnion,Set.mem_image,exists_prop]


theorem lex_max {T : Set Vec} (hc : IsCompact T) (ht : T.Nonempty) :
    ∃ u ∈ T, ∀ v ∈ T, v.1 ≤ u.1 ∧ (v.1 = u.1 → v.2 ≤ u.2) := by
  obtain ⟨a,ha,hf⟩ := hc.exists_isMaxOn ht continuous_fst.continuousOn
  have hcap : IsCompact (T ∩ {v | v.1 = a.1}) :=
    hc.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨b,hb,hg⟩ := hcap.exists_isMaxOn ⟨a,ha,rfl⟩ continuous_snd.continuousOn
  have e : b.1 = a.1 := hb.2
  refine ⟨b,hb.1,fun v hv => ⟨?_,?_⟩⟩
  · rw [e]
    exact hf hv
  · intro eq
    exact hg (show v ∈ T ∩ {v | v.1 = a.1} from ⟨hv,eq.trans e⟩)

structure Winner (D : Complex V) (s : Finset (Label D)) (o : Label D)
    (m n : ℕ) (x : V → Vec) : Prop where
  nice : legit D s o m
  fit : x ∈ feasible D s o
  best : ∀ v ∈ scores V m n, v.1 ≤ alpha * charge D s n x ∧
    (v.1 = alpha * charge D s n x → v.2 ≤ energy x)

theorem winner {m n : ℕ} {u : Vec} (h : u ∈ scores V m n) :
    ∃ (D : Complex V) (s : Finset (Label D)) (o : Label D) (x : V → Vec),
    Winner D s o m n x ∧ u.1 ≤ alpha * charge D s n x := by
  obtain ⟨w,hw,hw'⟩ := lex_max (scores_compact _ _) ⟨u,h⟩
  obtain ⟨D,s,o,a,x,b,rfl⟩ := mem_scores.mp hw
  exact ⟨D,s,o,x,⟨a,b,hw'⟩,(hw' u h).1⟩

end Oct.Extremal
