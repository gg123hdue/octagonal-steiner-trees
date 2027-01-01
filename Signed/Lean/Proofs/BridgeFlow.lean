import BridgeRoot
/-! No omission or repetition of the original marks and labelled edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
variable [DecidableEq M] [DecidableEq J]

def upstream (T : Topology M J) (e : M ⊕ J) (ls : List (M ⊕ J)) :=
  match T.outgoing.symm e with
  | none => 0
  | some (p,_) => ls.count (Sum.inr p : M ⊕ J)

omit [DecidableEq M] [DecidableEq J] in
theorem all_join (e : M ⊕ J) (j : J) (l y : Limb M J) :
    (Limb.fork e j l y).all.Perm (e :: (l.all ++ y.all)) := by
  change (e :: l.key :: y.key :: (l.edges ++ y.edges)).Perm
    (e :: l.key :: (l.edges ++ (y.key :: y.edges)))
  exact ((List.perm_middle.symm).cons _).cons _

theorem upstream_tip (T : Topology M J) (e : M ⊕ J) (i : M) :
    upstream T e [.inl i] = 0 := by
  unfold upstream
  split <;> simp

theorem upstream_fork (T : Topology M J) (e : M ⊕ J) (j : J) (b : Bool) (l y : Limb M J) :
    upstream T e (Limb.fork (.inr j) j l y).all =
    upstream T e l.all + upstream T e y.all +
      (if T.child j b=e then 1 else 0) + (if T.child j (!b)=e then 1 else 0) := by
  have eq (c : Bool) : T.child j c=e ↔ some (j,c)=T.outgoing.symm e :=
    T.outgoing.eq_symm_apply.symm
  unfold upstream
  simp only [eq]
  cases T.outgoing.symm e with
  | none => simp
  | some k =>
    rcases k with ⟨p,v⟩
    dsimp only
    rw [(all_join _ _ _ _).count_eq]
    by_cases jp : j=p
    · subst p
      cases b <;> cases v <;> simp [List.count_append]
    · simp [List.count_append,jp]

theorem Down.flow {x : Limb M J} (h : Down T τ x) (e : M ⊕ J) :
    x.all.count e = upstream T e x.all + if x.key = e then 1 else 0 := by
  induction h with
  | tip i =>
    change List.count e [.inl i] = upstream T e [.inl i] + if Sum.inl i = e then 1 else 0
    rw [upstream_tip]
    by_cases p : Sum.inl i=e <;> simp [p]
  | @fork j l v b hl hr first last cycle ih ig =>
    rw [upstream_fork T e j b,(all_join _ _ _ _).count_eq]
    simp only [List.count_cons,List.count_append,ih,ig,first,last,beq_iff_eq]
    rw [Limb.key]
    omega

theorem Down.labels {x : Limb M J} (h : Down T τ x) :
    x.marks.count none = 0 ∧ ∀ i : M, x.marks.count (some i) = x.all.count (.inl i) := by
  induction h with
  | tip i => simp [Limb.all,Limb.edges,Limb.key,Limb.marks,List.count_cons]
  | @fork j l v b hl hr first last cycle ih ig =>
    rw [Limb.marks]
    constructor
    · simp [ih.1,ig.1]
    · intro i
      rw [(all_join _ _ _ _).count_eq]
      simp [ih.2 i,ig.2 i]

theorem Down.hit {x : Limb M J} (h : Down T τ x) (root : x.key=T.outgoing none)
    (e : M ⊕ J) : x.all.count e = 1 := by
  suffices ∀ n : ℕ, ∀ a, T.depth a < n → x.all.count a = 1 from
    this (T.depth e+1) e (by omega)
  intro n
  induction n with
  | zero => intro a ha;omega
  | succ n ih =>
    intro a ha
    rw [h.flow,root,upstream]
    simp only [←T.outgoing.eq_symm_apply]
    cases p : T.outgoing.symm a with
    | none => simp
    | some y =>
      rcases y with ⟨j,b⟩
      have lt := T.parent_lt p
      simp [ih _ (by omega : T.depth (.inr j)<n)]

variable [Fintype M] [Fintype J]

theorem Down.covers {x : Limb M J} (h : Down T τ x) (root : x.key=T.outgoing none) :
    x.all.Perm Finset.univ.toList ∧
    (x.marks++[none]).Perm Finset.univ.toList := by
  constructor
  · apply List.perm_iff_count.mpr
    intro e
    rw [h.hit root e,List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
  · apply List.perm_iff_count.mpr
    intro i
    rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
    cases i with
    | none => simp [h.labels.1]
    | some i => simp [h.labels.2 i,h.hit root]

/-- Rooting the binary tree at a bare leaf, before choosing a cherry. -/
theorem starting (T : Topology M J) (τ : Colour ≃ Colour) :
    ∃ x y : Limb M J, x.key=y.key ∧ Track T τ y.root x ∧ Track T τ x.root y ∧
      (x.full y).Perm Finset.univ.toList ∧ (x.marks++y.marks).Perm Finset.univ.toList ∧
      x.marks.length=Fintype.card M := by
  obtain ⟨x,h,root⟩ := downward T τ (T.outgoing none)
  obtain ⟨keys,marks⟩ := h.covers root
  refine ⟨x,.tip (T.outgoing none) none,root,?_,?_,?_,marks,?_⟩
  · have track := h.track
    rw [root] at track
    simp only [Motion.Tree.parent,Equiv.symm_apply_apply,Option.map_none] at track
    exact track
  · apply Track.tip
    exact .inr ⟨by simp [Motion.Tree.parent,leaf],by rw [h.vertex,root]⟩
  · simpa [Limb.full,Limb.edges] using keys
  · have n := marks.length_eq
    simp at n
    exact n

end Oct.Bridge.Rooted
