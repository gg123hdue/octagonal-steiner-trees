import BridgeDisjoint
/-! No interior vertex or crossing in a minimum network, with no prior tree, embedding or smoothness hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked


structure Least {X : Type*} (d : X → X → ℝ) (A : Finset X)
    (K : List (X × X)) : Prop where
  travel : Travel d
  covers : Network A K
  minimum : weight d K ≤ steiner d A

namespace Least
variable {X : Type*} {d : X → X → ℝ} {A : Finset X}
  {K L : List (X × X)} {e f : X × X} {x y z : X}

theorem perm (h : Least d A K) (p : K.Perm L) : Least d A L :=
  ⟨h.travel,h.covers.perm p,(weight_perm d p).symm.le.trans h.minimum⟩

/-- Replacing the link by any connection through the remaining network
cannot lower the bill. -/
theorem substitute (h : Least d A (e::K)) (tail : ∀ f ∈ K, f ∈ L)
    (path : Linked L e.1 e.2) : weight d (e::K) ≤ weight d L := by
  apply h.minimum.trans
  apply steiner_le h.travel
  intro x hx y hy P hp
  apply h.covers x hx y hy P
  intro f hf
  rcases List.mem_cons.mp hf with rfl|h'
  · exact path P hp
  · exact hp f (tail f h')

theorem indispensable (h : Least d A (e::K)) (pos : 0 < d e.1 e.2) :
    ¬Linked K e.1 e.2 := by
  intro l
  have g := h.substitute (L:=K) (fun _ he => he) l
  rw [weight_cons] at g
  linarith

theorem cut (h : Least d A (e::K)) (pos : 0 < d e.1 e.2) :
    ∃ a ∈ A, ∃ b ∈ A, Linked K e.1 a ∧ Linked K e.2 b := by
  have bad : ¬Network A K := by
    intro n
    have le := h.minimum.trans (steiner_le h.travel n)
    rw [weight_cons] at le
    linarith
  unfold Network at bad
  push Not at bad
  obtain ⟨a,ha,b,hb,unlinked⟩ := bad
  rcases (linked_cons e).mp (h.covers _ ha _ hb) with l|⟨l,r⟩|⟨l,r⟩
  · exact (unlinked l).elim
  · exact ⟨a,ha,b,hb,l.symm,r⟩
  · exact ⟨b,hb,a,ha,r,l.symm⟩

theorem support (h : Least d A K) (he : e ∈ K) (pos : 0 < d e.1 e.2) :
    ∃ t ∈ A, Linked K e.1 t := by
  classical
  have p := List.perm_cons_erase he
  obtain ⟨t,ht,_,_,g,_⟩ := (h.perm p).cut pos
  exact ⟨t,ht,g.mono fun _ hf => p.mem_iff.mpr (List.mem_cons_of_mem _ hf)⟩

/-- The open lens contains no vertex in the same component. -/
theorem lens (h : Least d A K) (he : e ∈ K) (link : Linked K e.1 z)
    (left : d e.1 z < d e.1 e.2) (right : d z e.2 < d e.1 e.2) : False := by
  classical
  have p := List.perm_cons_erase he
  have g := h.perm p
  have l : Linked (e::K.erase e) z e.1 :=
    link.symm.mono fun _ hf => p.mem_iff.mp hf
  have alt : Linked (K.erase e) z e.1 ∨ Linked (K.erase e) z e.2 := by
    rcases (linked_cons e).mp l with l|⟨l,_⟩|⟨l,_⟩
    · exact .inl l
    · exact .inl l
    · exact .inr l
  rcases alt with l|l
  · have b := g.substitute (L:=(z,e.2)::K.erase e)
      (fun _ hf => List.mem_cons_of_mem _ hf)
      ((l.symm.mono fun _ hf => List.mem_cons_of_mem _ hf).trans
        (linked_edge (x:=z) (y:=e.2) List.mem_cons_self))
    exact (not_le.mpr (add_lt_add_left right _)) b
  · have b := g.substitute (L:=(e.1,z)::K.erase e)
      (fun _ hf => List.mem_cons_of_mem _ hf)
      ((linked_edge (x:=e.1) (y:=z) List.mem_cons_self).trans
        (l.mono fun _ hf => List.mem_cons_of_mem _ hf))
    exact (not_le.mpr (add_lt_add_left left _)) b

theorem no_mark (h : Least d A K) (he : e ∈ K) (hz : z ∈ A)
    (left : d e.1 z < d e.1 e.2) (right : d z e.2 < d e.1 e.2) : False := by
  obtain ⟨a,ha,l⟩ := h.support he ((h.travel.nn _ _).trans_lt left)
  exact h.lens he (l.trans (h.covers _ ha _ hz)) left right

theorem no_node (h : Least d A K) (he : e ∈ K) (hf : f ∈ K)
    (pos : 0 < d f.1 f.2) (hz : z = f.1 ∨ z = f.2)
    (left : d e.1 z < d e.1 e.2) (right : d z e.2 < d e.1 e.2) : False := by
  obtain ⟨a,ha,l⟩ := h.support he ((h.travel.nn _ _).trans_lt left)
  obtain ⟨b,hb,r⟩ := h.support hf pos
  have w := (l.trans (h.covers _ ha _ hb)).trans r.symm
  apply h.lens he _ left right
  rcases hz with rfl|rfl
  · exact w
  · exact w.trans (linked_edge hf)


/-- Subdivision through a point on an intrinsic shortest path preserves
global optimality, including multiplicities in the edge list. -/
theorem subdivide (h : Least d A (f::K))
    (along : d f.1 z + d z f.2 ≤ d f.1 f.2) :
    Least d A ((f.1,z)::(z,f.2)::K) := by
  refine ⟨h.travel,?_,?_⟩
  · intro x hx y hy P hp
    apply h.covers x hx y hy P
    intro e he
    rcases List.mem_cons.mp he with rfl|h'
    · exact (hp _ List.mem_cons_self).trans (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  · apply le_trans _ h.minimum
    change d f.1 z + (d z f.2 + weight d K) ≤ d f.1 f.2 + weight d K
    linarith

/-- A shortest path for one edge may not enter the open lens of any
other edge. No smoothness or strict convexity of the metric is needed. -/
theorem separate (h : Least d A K) (he : e ∈ K) (hf : f ∈ K) (ne : e ≠ f)
    (left : d e.1 z < d e.1 e.2) (right : d z e.2 < d e.1 e.2)
    (pos : 0 < d f.1 f.2) (along : d f.1 z + d z f.2 ≤ d f.1 f.2) : False := by
  classical
  have p := List.perm_cons_erase hf
  have rest := (List.mem_cons.mp (p.mem_iff.mp he)).resolve_left ne
  have sub := (h.perm p).subdivide along
  have head : e ∈ (f.1,z)::(z,f.2)::K.erase f :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rest)
  by_cases hz : 0 < d f.1 z
  · exact sub.no_node head List.mem_cons_self hz (.inr rfl) left right
  · have h' : 0 < d z f.2 := by linarith [h.travel.tri f.1 z f.2]
    exact sub.no_node head (List.mem_cons_of_mem _ List.mem_cons_self)
      h' (.inl rfl) left right

end Least


end Oct.Bridge.Rooted
