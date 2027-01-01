import BridgePorts
/-! Parent and station recovery from the outgoing bijection. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
variable {j : J}

def Heads (T : Topology M J) (j : J) := T.outgoing none = .inr j

theorem Heads.root (h : Heads T j) : T.parent (.inr j) = none := by
  rw [←show T.outgoing none = .inr j from h]
  simp [Motion.Tree.parent]

theorem Heads.at_tip (h : Heads T j) (i : Option M) :
    ∃ a, Across T (leafKey T i) (leaf i) (joint a) := by
  cases i with
  | none =>
    refine ⟨j,.inr ⟨?_,?_⟩⟩
    · simp [Motion.Tree.parent,leafKey,leaf]
    · rw [leafKey,show T.outgoing none = .inr j from h];rfl
  | some i =>
    obtain ⟨p,hp⟩ := T.outgoing.surjective (.inl i)
    rcases p with _|⟨a,b⟩
    · rw [show T.outgoing none = .inr j from h] at hp
      contradiction
    · refine ⟨a,.inl ⟨rfl,?_⟩⟩
      change joint a = T.parent (.inl i)
      exact (parent_iff T _ _).mpr ⟨b,hp⟩

def Heads.tip (h : Heads T j) (i : Option M) := Classical.choose (h.at_tip i)
theorem Heads.across (h : Heads T j) (i : Option M) :
    Across T (leafKey T i) (leaf i) (joint (h.tip i)) := Classical.choose_spec (h.at_tip i)

theorem Heads.reach (h : Heads T j) (τ : Colour ≃ Colour) (a : J) :
    Relation.ReflTransGen
      (fun b c : J => (joint b : Node M J) ≠ joint c ∧
        ∃ i k, port T τ b i = port T τ c k) j a := by
  let R := fun b c : J => (joint b : Node M J) ≠ joint c ∧
    ∃ i k, port T τ b i = port T τ c k
  suffices ∀ n : ℕ, ∀ b, T.depth (.inr b) < n → Relation.ReflTransGen R j b from
    this (T.depth (.inr a)+1) a (by omega)
  intro n
  induction n with
  | zero => intro b hb;omega
  | succ n ih =>
    intro b hb
    obtain ⟨p,hp⟩ := T.outgoing.surjective (.inr b)
    rcases p with _|⟨c,v⟩
    · rw [show T.outgoing none = .inr j from h] at hp
      rw [←Sum.inr.inj hp]
    · have child : T.child c v = .inr b := hp
      have lt : T.depth (.inr c) < T.depth (.inr b) := by rw [←child];exact T.step _ _
      apply (ih c (by omega)).tail
      have ne : c ≠ b := by rintro rfl; exact lt_irrefl _ lt
      refine ⟨by simp [joint,ne],τ (T.colour (T.child c v)),τ (T.colour (.inr b)),?_⟩
      rw [port_child,port_joint,child]

variable [Fintype M] [Fintype J]

theorem station_exists (T : Topology M J) (many : 2 ≤ Fintype.card M) :
    ∃ j, Heads T j := by
  have num := T.edge_count
  rw [Fintype.card_sum] at num
  have ne : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j,_,min⟩ := Finset.exists_min_image (Finset.univ : Finset J)
    (fun j => T.depth (.inr j)) Finset.univ_nonempty
  obtain ⟨p,hp⟩ := T.outgoing.surjective (.inr j)
  rcases p with _|⟨k,v⟩
  · exact ⟨j,hp⟩
  · have lt : T.depth (.inr k) < T.depth (.inr j) := by rw [←hp];exact T.step _ _
    exact (not_lt_of_ge (min k (Finset.mem_univ _)) lt).elim

end Oct.Bridge.Rooted
