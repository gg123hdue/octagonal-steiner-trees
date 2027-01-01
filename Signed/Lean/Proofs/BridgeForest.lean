import BridgeMinimal
/-! An abstract positive minimum tree has an injective set of nodes; the interiors of arbitrary minimizing edge arcs do not meet. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked


variable {M J X : Type} {T : Topology M J} {lift : Node M J → X}
  {d : X → X → ℝ} {A : Finset X} {e f : M ⊕ J}

namespace Arbor

def edge (T : Topology M J) (lift : Node M J → X) (i : M ⊕ J) :=
  (lift (T.parent i),lift (some i))

def level (T : Topology M J) : Node M J → ℕ
  | none => 0
  | some i => T.depth i + 1

theorem below (T : Topology M J) (i : M ⊕ J) :
    level T (T.parent i) < level T (some i) := by
  unfold Motion.Tree.parent
  cases h : T.outgoing.symm i with
  | none => simp [level]
  | some q =>
    rcases q with ⟨j,b⟩
    exact Nat.succ_lt_succ (T.parent_lt h)

theorem route {K : List (X × X)} (keep : ∀ i ≠ e, edge T lift i ∈ K)
    (u : Node M J) (limit : level T u ≤ level T (some e)) (ne : u ≠ some e) :
    Linked K (lift none) (lift u) := by
  cases u with
  | none => exact Linked.self _ _
  | some f =>
    have first := below T f
    have inside := first.trans_le limit
    have l := route keep (T.parent f) inside.le
      (fun eq => inside.ne (congrArg (level T) eq))
    exact l.trans (linked_edge (keep f (fun eq => ne (congrArg some eq))))
termination_by level T u
decreasing_by subst_vars; exact below _ _

variable [Fintype M] [Fintype J]

theorem occurs (T : Topology M J) (lift : Node M J → X) (i : M ⊕ J) :
    edge T lift i ∈ T.net lift :=
  List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩

theorem exclude (h : Least d A (T.net lift))
    (pos : ∀ i, 0 < d (lift (T.parent i)) (lift (some i)))
    (u : Node M J) (limit : level T u ≤ level T (some e)) (ne : u ≠ some e) :
    lift u ≠ lift (some e) := by
  classical
  let I := (Finset.univ : Finset (M ⊕ J)).toList
  let K := (I.erase e).map (edge T lift)
  have mem (i : M ⊕ J) : i ∈ I := Finset.mem_toList.mpr (Finset.mem_univ _)
  have p := List.perm_cons_erase (mem e)
  have l : Least d A (edge T lift e :: K) := h.perm (p.map (edge T lift))
  have keep (i : M ⊕ J) (hi : i ≠ e) : edge T lift i ∈ K :=
    List.mem_map.mpr ⟨i,(List.mem_cons.mp (p.mem_iff.mp (mem i))).resolve_left hi,rfl⟩
  have left := route keep _ (below T e).le
    (fun eq => (below T e).ne (congrArg (level T) eq))
  have right := route keep u limit ne
  intro eq
  rw [eq] at right
  exact l.indispensable (pos _) (left.symm.trans right)

theorem injective (h : Least d A (T.net lift))
    (pos : ∀ i, 0 < d (lift (T.parent i)) (lift (some i))) : Function.Injective lift := by
  intro u v eq
  by_contra ne
  cases u with
  | none =>
    cases v with
    | none => exact ne rfl
    | some e => exact exclude h pos none (Nat.zero_le _) ne eq
  | some f =>
    cases v with
    | none => exact exclude h pos none (Nat.zero_le _) (Ne.symm ne) eq.symm
    | some e =>
      rcases le_total (level T (some f)) (level T (some e)) with le|le
      · exact exclude h pos _ le ne eq
      · exact exclude h pos _ le (Ne.symm ne) eq.symm


/-- The arc for each named edge can be chosen independently. Its
parameter need not be proportional to arclength. -/
theorem embedded (h : Least d A (T.net lift))
    (pos : ∀ i, 0 < d (lift (T.parent i)) (lift (some i)))
    {γ : M ⊕ J → ℝ → X}
    (geodesic : ∀ i s, s ∈ Set.Ioo (0:ℝ) 1 →
      let x := lift (T.parent i)
      let y := lift (some i)
      let z := γ i s
      d x z < d x y ∧ d z y < d x y ∧ d x z + d z y ≤ d x y) :
    Embedded T lift γ := by
  have unique := injective h pos
  refine ⟨unique,?_,?_⟩
  · intro i s hs u eq
    obtain ⟨l,r,_⟩ := geodesic i s hs
    have g := (T.connected lift (T.parent i)).symm.trans (T.connected lift u)
    rw [← eq] at g
    exact h.lens (occurs T lift i) g l r
  · intro i j ne s t hs ht eq
    obtain ⟨l,r,_⟩ := geodesic i s hs
    obtain ⟨_,_,k⟩ := geodesic j t ht
    rw [← eq] at k
    exact h.separate (occurs T lift i) (occurs T lift j)
      (fun w => ne (Option.some.inj (unique (congrArg Prod.snd w)))) l r (pos j) k

end Arbor


end Oct.Bridge.Rooted
