import BridgeRoot
import OctIncidence
/-! The three ports at each genuine junction, the unique port at a terminal, and the unrooted station tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {M J : Type} {T : Topology M J}
variable {e : M ⊕ J} {x : Node M J} {i : Option M} {j : J}
def arms (T : Topology M J) : Pressure.Arms (Node M J) (M ⊕ J) := ⟨T.parent,some⟩

def leafKey (T : Topology M J) : Option M → M ⊕ J
  | none => T.outgoing none
  | some i => .inl i

theorem parent_child (T : Topology M J) (j : J) (b : Bool) : T.parent (T.child j b)=joint j :=
  by simp [Motion.Tree.parent,Motion.Tree.child,joint]

theorem parent_iff (T : Topology M J) (e : M ⊕ J) (j : J) :
    joint j = T.parent e ↔ ∃ b, T.child j b = e := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := T.outgoing.surjective e
    rcases p with _|⟨k,b⟩
    · simp [Motion.Tree.parent,joint] at h
    · have eq : j=k := by simpa [Motion.Tree.parent,joint] using h
      exact ⟨b,by rw [eq]⟩
  · rintro ⟨b,rfl⟩
    exact (parent_child _ _ _).symm

theorem leaf_injective : Function.Injective (leaf (M:=M) (J:=J)) := by
  rintro (_|a) (_|b) h <;> simp [leaf] at h ⊢
  assumption

theorem label_is_not_joint (i : Option M) (j : J) : leaf i ≠ joint j := by
  cases i <;> simp [leaf,joint]

theorem no_loop (T : Topology M J) (e : M ⊕ J) : T.parent e ≠ some e := by
  obtain ⟨p,rfl⟩ := T.outgoing.surjective e
  rcases p with _|⟨j,b⟩
  · simp [Motion.Tree.parent]
  · change T.parent (T.child j b) ≠ some (T.child j b)
    rw [parent_child,joint]
    intro h
    have e := Option.some.inj h
    exact (T.step j b).ne (congrArg T.depth e)

theorem leaf_iff (T : Topology M J) (i : Option M) (e : M ⊕ J) :
    leaf i=T.parent e ∨ leaf i=some e ↔ leafKey T i=e := by
  cases i with
  | none =>
    obtain ⟨p,rfl⟩ := T.outgoing.surjective e
    cases p <;> simp [Motion.Tree.parent,leaf,leafKey]
  | some i =>
    obtain ⟨p,rfl⟩ := T.outgoing.surjective e
    cases p <;> simp [Motion.Tree.parent,leaf,leafKey]

theorem Across.key (h : Across T e (leaf i) x) : leafKey T i=e := by
  apply (leaf_iff T i e).mp
  rcases h with h|h
  · exact .inr h.1
  · exact .inl h.1

def port (T : Topology M J) (τ : Colour ≃ Colour) (j : J) (c : Colour) :=
  if τ (T.colour (.inr j))=c then Sum.inr j else
  if τ (T.colour (T.child j true))=c then T.child j true else T.child j false

theorem port_paint (T : Topology M J) (τ : Colour ≃ Colour) (j : J) (c : Colour) :
    τ (T.colour (port T τ j c))=c := by
  unfold port
  split
  · assumption
  next ac =>
    split
    · assumption
    next bc =>
      have ab := τ.injective.ne (T.before j true)
      have ad := τ.injective.ne (T.before j false)
      have bd := τ.injective.ne (T.after j)
      have three : ∀ a b c d : Fin 3, a≠b → a≠d → b≠d → a≠c → b≠c → d=c := by
        intro a b c d ab ad bd ac bc
        have ne {x y : Fin 3} (h : x≠y) : x.val ≠ y.val := fun e => h (Fin.ext e)
        have := ne ab;have := ne ad;have := ne bd;have := ne ac;have := ne bc
        apply Fin.ext
        omega
      exact three _ _ _ _ ab ad bd ac bc

theorem port_unique (T : Topology M J) (τ : Colour ≃ Colour) (j : J) :
    Function.Injective (port T τ j) := by
  intro i k h
  rw [←port_paint T τ j i,←port_paint T τ j k,h]

theorem port_joint (T : Topology M J) (τ : Colour ≃ Colour) (j : J) :
    port T τ j (τ (T.colour (.inr j))) = .inr j := by simp [port]

theorem port_child (T : Topology M J) (τ : Colour ≃ Colour) (j : J) (b : Bool) :
    port T τ j (τ (T.colour (T.child j b))) = T.child j b := by
  have first : T.colour (.inr j) ≠ T.colour (T.child j b) := T.before j b
  have second : T.colour (T.child j true) ≠ T.colour (T.child j false) := T.after j
  cases b <;> simp [port,first,second]

theorem port_incident (T : Topology M J) (τ : Colour ≃ Colour) (j : J) (c : Colour) :
    joint j=T.parent (port T τ j c) ∨ joint j=some (port T τ j c) := by
  unfold port
  split
  · exact .inr rfl
  · split <;> exact .inl (parent_child _ _ _).symm

theorem port_of_across {j : J} {x : Node M J} (τ : Colour ≃ Colour)
    (h : Across T e (joint j) x) :
    port T τ j (τ (T.colour e)) = e := by
  rcases h with ⟨a,_⟩|⟨a,_⟩
  · rw [←Option.some.inj a]
    exact port_joint _ _ _
  · obtain ⟨b,rfl⟩ := (parent_iff T _ _).mp a
    exact port_child _ _ _ _

variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]

theorem ports (T : Topology M J) (τ : Colour ≃ Colour) (j : J) :
    (arms T).star (joint j) = Finset.univ.image (port T τ j) := by
  ext e
  rw [Pressure.Arms.star,Finset.mem_filter]
  simp only [arms,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (h|h)
    · obtain ⟨b,rfl⟩ := (parent_iff T _ _).mp h
      exact ⟨_,port_child T τ j b⟩
    · rw [←Option.some.inj h]
      exact ⟨_,port_joint T τ j⟩
  · rintro ⟨c,rfl⟩
    exact port_incident _ _ _ _

theorem terminal_port (T : Topology M J) (i : Option M) :
    (arms T).star (leaf i) = {leafKey T i} := by
  ext e
  simp only [Pressure.Arms.star,arms,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton,leaf_iff]
  exact eq_comm

end Oct.Bridge.Rooted
