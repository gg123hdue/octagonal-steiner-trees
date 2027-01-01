import MarkedSpan
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.List.OfFn

/-!
Connectivity is a closed constraint on a finite list of variable pairs.
The ambient point space need only be Hausdorff. In particular the topology
used here is the original barycentric topology, not a varying quotient.
-/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
variable {X : Type*} {K : List (X × X)} {x y : X}

theorem Linked.self (K : List (X × X)) (x : X) : Linked K x x := fun _ _ => Iff.rfl

theorem Linked.mono {L : List (X × X)} (h : Linked K x y)
    (sub : ∀ e ∈ K, e ∈ L) : Linked L x y := fun P hp => h P fun e he => hp _ (sub e he)

theorem linked_nil : Linked [] x y ↔ x=y := by
  constructor
  · intro h
    exact (h (x = ·) (by simp)).mp rfl
  · rintro rfl
    exact Linked.self _ _

theorem linked_cons (e : X × X) :
    Linked (e::K) x y ↔
    Linked K x y ∨ (Linked K x e.1 ∧ Linked K e.2 y) ∨
                     (Linked K x e.2 ∧ Linked K e.1 y) := by
  constructor
  · intro h
    let P := fun z => Linked K x z ∨ (Linked K x e.1 ∧ Linked K e.2 z) ∨
      (Linked K x e.2 ∧ Linked K e.1 z)
    have both : P e.1 ↔ P e.2 := by
      constructor
      · rintro (q|⟨q,_⟩|⟨q,_⟩)
        · exact Or.inr (Or.inl ⟨q,Linked.self _ _⟩)
        · exact Or.inr (Or.inl ⟨q,Linked.self _ _⟩)
        · exact Or.inl q
      · rintro (q|⟨q,_⟩|⟨q,_⟩)
        · exact Or.inr (Or.inr ⟨q,Linked.self _ _⟩)
        · exact Or.inl q
        · exact Or.inr (Or.inr ⟨q,Linked.self _ _⟩)
    have hp : ∀ f ∈ e::K, P f.1 ↔ P f.2 := by
      intro f hf
      rcases List.mem_cons.mp hf with eq|u
      · rw [eq]
        exact both
      have along : Linked K f.1 f.2 := linked_edge u
      have rel (z : X) : Linked K z f.1 ↔ Linked K z f.2 :=
        ⟨fun q => q.trans along,fun q => q.trans along.symm⟩
      simp only [P,rel]
    exact (h P hp).mp (Or.inl (Linked.self _ _))
  · have lift {a b : X} (q : Linked K a b) : Linked (e::K) a b :=
      q.mono fun _ he => List.mem_cons_of_mem _ he
    have cross : Linked (e::K) e.1 e.2 := linked_edge List.mem_cons_self
    rintro (q|⟨u,v⟩|⟨u,v⟩)
    · exact lift q
    · exact ((lift u).trans cross).trans (lift v)
    · exact ((lift u).trans cross.symm).trans (lift v)

variable {Y : Type*} [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]

theorem closed_linked {n : ℕ} (e : Fin n → Y → X × X)
    (he : ∀ i, Continuous (e i)) (u v : Y → X)
    (hu : Continuous u) (hv : Continuous v) :
    IsClosed {y | Linked (List.ofFn (fun i => e i y)) (u y) (v y)} := by
  induction n generalizing u v with
  | zero => simpa only [List.ofFn_zero,linked_nil] using isClosed_eq hu hv
  | succ n ih =>
    let f : Fin n → Y → X × X := fun i => e i.succ
    have hf : ∀ i, Continuous (f i) := fun _ => he _
    have a := (he 0).fst
    have b := (he 0).snd
    simp only [List.ofFn_succ,linked_cons,Set.ofPred_or,Set.ofPred_and]
    exact (ih f hf u v hu hv).union
      (((ih f hf u _ hu a).inter (ih f hf _ v b hv)).union
       ((ih f hf u _ hu b).inter (ih f hf _ v a hv)))

def feasible (A : Finset X) (n : ℕ) : Set (Fin n → X × X) :=
  {u | Network A (List.ofFn u)}

theorem closed_feasible (A : Finset X) (n : ℕ) : IsClosed (feasible A n) := by
  simp only [feasible,Network,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_iInter fun j => isClosed_iInter fun _ =>
    closed_linked (n:=n) (fun k (u : Fin n → X × X) => u k) (fun k => continuous_apply k)
      (fun _ => i) (fun _ => j) continuous_const continuous_const

omit [T2Space X] in
theorem continuous_weight {d : X → X → ℝ} (h : Continuous (fun u : X × X => d u.1 u.2))
    {n : ℕ} (e : Fin n → Y → X × X) (he : ∀ i, Continuous (e i)) :
    Continuous (fun y => weight d (List.ofFn (fun i => e i y))) := by
  induction n with
  | zero => simpa only [List.ofFn_zero,weight_nil] using
      (continuous_const : Continuous (fun _ : Y => (0:ℝ)))
  | succ n ih =>
    simp only [List.ofFn_succ,weight_cons]
    exact (h.comp (he 0)).add (ih (fun i => e i.succ) (fun _ => he _))

end Oct.Marked
