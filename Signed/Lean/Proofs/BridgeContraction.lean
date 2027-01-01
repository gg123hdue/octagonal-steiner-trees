import BridgeJunctions
/-! The contraction dichotomy with actual arc lengths and developed positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

open Classical
namespace Fibres
variable {M J C : Type} {Z : Fibres M J C} {c : C} {t : ℝ}

structure Drawing (Z : Fibres M J C) (t : ℝ) where
  length : M ⊕ J → ℝ
  point : C → V
  nonneg : ∀ e, 0≤length e
  contracts : ∀ e, length e=0 ↔ Z.src e=Z.dst e
  diff : ∀ e, point (Z.dst e) - point (Z.src e) = Z.T.diff t length e

def markEdge (Z : Fibres M J C) : Option M → M ⊕ J
  | none => Z.T.outgoing none
  | some x => .inl x
def Drawing.radius (P : Drawing Z t) (m : Option M) := P.length (Z.markEdge m)
def Drawing.tip (P : Drawing Z t) (m : Option M) := P.point (Z.mark m)

theorem src_root (Z : Fibres M J C) : Z.src (Z.T.outgoing none)=Z.mark none := by
  rw [src,Equiv.symm_apply_apply]

theorem Drawing.directed (P : Drawing Z t) (e : M ⊕ J) :
    P.point (Z.dst e) - P.point (Z.src e) =
      P.length e • axis t (Z.forward e,Z.T.colour e) := by
  rw [P.diff]
  change (Z.T.sgn e*P.length e) • ray t (Z.T.colour e) =
    P.length e • signed (Z.forward e) (ray t (Z.T.colour e))
  rw [Z.forward_value]
  cases Z.forward e <;> simp [signed]

theorem Drawing.positive (P : Drawing Z t) {e : M ⊕ J} (u : Z.src e ≠ Z.dst e) :
    0<P.length e := lt_of_le_of_ne (P.nonneg _) (fun h => u ((P.contracts _).mp h.symm))

variable [Fintype M] [Fintype J]

theorem Drawing.ends (P : Drawing Z t) (h : Z.Leaves) (m : Option M) :
    0<P.radius m := by
  apply P.positive
  cases m with
  | none => rw [markEdge,src_root];exact h.root
  | some m => exact h.mark m

theorem Minimal.uncollapsed (h : Z.Minimal t)
    (small : ∀ c, Fintype.card (Z.Centres c)≤1) :
    Function.Injective Z.free ∧ ∀ e, Z.src e≠Z.dst e := by
  have inj : Function.Injective Z.free := by
    intro i j u
    exact congrArg Subtype.val ((Fintype.card_le_one_iff.mp (small (Z.free j))) ⟨i,u⟩ ⟨j,rfl⟩)
  refine ⟨inj,?_⟩
  rintro (m|j)
  · exact h.leaves.mark m
  · intro eq
    unfold src at eq
    cases g : Z.T.outgoing.symm (.inr j) with
    | none =>
      rw [g] at eq
      exact h.leaves.avoid none j eq.symm
    | some d =>
      obtain ⟨i,b⟩ := d
      rw [g] at eq
      have same : i=j := inj eq
      subst i
      exact Nat.lt_irrefl _ (Z.T.parent_lt g)

theorem Minimal.root_at (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c)) :
    Z.dst (Z.T.outgoing none)=c := by
  obtain ⟨⟨j,e⟩⟩ : Nonempty (Z.Centres c) := Fintype.card_pos_iff.mp (by omega)
  exact (h.traceRoot crowded j).mp e

theorem Minimal.link_at (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c)) :
    (∀ m, Z.mark m≠c) ∧
    (∀ m, Z.src (.inl m)=c) ∧
    (∀ j, Z.T.outgoing none≠.inr j → Z.src (.inr j)=c) := by
  obtain ⟨⟨j,e⟩⟩ : Nonempty (Z.Centres c) := Fintype.card_pos_iff.mp (by omega)
  have avoid (m : Option M) : Z.mark m≠c := fun eq => h.leaves.avoid m j (e.trans eq.symm)
  have other (g : M ⊕ J) (ne : Z.T.outgoing none≠g) : Z.src g=c := by
    unfold src
    cases x : Z.T.outgoing.symm g with
    | none => exact False.elim (ne (by rw [←x,Equiv.apply_symm_apply]))
    | some pair => exact (h.all_at crowded).1 pair.1
  refine ⟨avoid,?_,fun i u => other _ u⟩
  intro m
  apply other
  intro eq
  have u := h.root_at crowded
  rw [eq] at u
  exact avoid (some m) u

def Minimal.boundaryArm (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c))
    (m : Option M) : Z.Arm c := by
  refine ⟨Z.markEdge m,?_⟩
  cases m with
  | none =>
    exact .inr ⟨h.root_at crowded,by rw [markEdge,src_root];exact (h.link_at crowded).1 _⟩
  | some m =>
    exact .inl ⟨(h.link_at crowded).2.1 _,(h.link_at crowded).1 _⟩

theorem Minimal.boundaryEquiv (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c)) :
    Function.Bijective (h.boundaryArm crowded) := by
  have disjoint (m : M) : Z.T.outgoing none≠.inl m := by
    intro eq
    have u := h.root_at crowded
    rw [eq] at u
    exact (h.link_at crowded).1 (some m) u
  have p : Function.Injective (h.boundaryArm crowded) := by
    intro i j e
    have q : Z.markEdge i=Z.markEdge j := congrArg Subtype.val e
    cases i <;> cases j
    · rfl
    · exact False.elim (disjoint _ q)
    · exact False.elim (disjoint _ q.symm)
    · simp [markEdge] at q
      rw [q]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨p,
    (h.all_at crowded).2.2.1.trans (h.collapse crowded).2.1.symm⟩
end Fibres

namespace Fibres
variable {M J C : Type} [Fintype M] [Fintype J] {Z : Fibres M J C} {c : C} {t : ℝ}

theorem Drawing.bare_cost (P : Drawing Z t) (h : Z.Minimal t)
    (crowded : 2≤Fintype.card (Z.Centres c)) :
    (∑ e,P.length e)=∑ m,P.radius m := by
  obtain ⟨j,root⟩ : ∃ j, Z.T.outgoing none=.inr j := by
    cases g : Z.T.outgoing none with
    | inl m =>
      have root := h.root_at crowded
      rw [g] at root
      exact False.elim ((h.link_at crowded).1 (some m) root)
    | inr j => exact ⟨j,rfl⟩
  have cost : (∑ i,P.length (.inr i)) = P.length (.inr j) := by
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    intro i _ ne
    refine (P.contracts _).mpr ?_
    rw [(h.link_at crowded).2.2 i (by rw [root];simp [ne.symm])]
    exact ((h.all_at crowded).1 i).symm
  rw [Fintype.sum_sum_type,cost,Fintype.sum_option,add_comm]
  simp only [Drawing.radius,markEdge,root]

theorem Drawing.bare_tip (P : Drawing Z t) (h : Z.Minimal t)
    (crowded : 2≤Fintype.card (Z.Centres c)) (m : Option M) :
    P.tip m-P.point c =
      P.radius m • axis t (Z.code c (h.boundaryArm crowded m)) := by
  change P.point (Z.mark m)-P.point c =
    P.length (Z.markEdge m) • axis t
      (if Z.src (Z.markEdge m)=c then Z.forward (Z.markEdge m) else !Z.forward (Z.markEdge m),
        Z.T.colour (Z.markEdge m))
  cases m with
  | some m =>
    have src := (h.link_at crowded).2.1 m
    have e := P.directed (.inl m)
    rw [src,dst] at e
    rw [markEdge,ite_eq_left src];exact e
  | none =>
    have src := (h.link_at crowded).1 none
    have e := P.directed (Z.T.outgoing none)
    rw [h.root_at crowded,src_root] at e
    rw [markEdge,src_root,ite_eq_right src,← neg_sub, e]
    simp only [axis,signed_flip,smul_neg]

end Fibres

structure Cross {ι : Type} (t : ℝ) (p : ι → V) (l : ι → ℝ) where
  centre : V
  a : Colour
  pure : IsPure t a
  index : ι ≃ Bool × Bool
  pos : ∀ i, 0<l i
  tips : ∀ i, p i-centre = l i • axis t (rect a (index i))

namespace Fibres

variable {M J C : Type} [Fintype M] [Fintype J] {Z : Fibres M J C} {c : C} {t : ℝ}

theorem Drawing.centred (P : Drawing Z t) (h : Z.Minimal t)
    (crowded : 2≤Fintype.card (Z.Centres c)) :
    ∃ K : Cross t P.tip P.radius, K.centre=P.point c := by
  have inhabited : Nonempty (Z.Centres c) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨star⟩ := h.charts c inhabited
  have many := (h.collapse crowded).2.1
  obtain ⟨a,p,e,code⟩ : ∃ a, IsPure t a ∧ Rectangle (Z.code c) a := by
    rcases (star.classify (by omega)).2 with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨0,.inl ⟨u,rfl⟩,v⟩
    · exact ⟨1,.inr ⟨u,rfl⟩,v⟩
  let g := Equiv.ofBijective _ (h.boundaryEquiv crowded)
  refine ⟨⟨P.point c,a,p,g.trans e,P.ends h.leaves,?_⟩,rfl⟩
  intro m
  rw [P.bare_tip h crowded,code]
  rfl

theorem Drawing.shape (P : Drawing Z t) (h : Z.Minimal t)
    (crowded : 2≤Fintype.card (Z.Centres c)) :
    Nonempty (Cross t P.tip P.radius) :=
  ⟨(P.centred h crowded).choose⟩

theorem Drawing.dichotomy (P : Drawing Z t) (h : Z.Minimal t) :
    (Function.Injective Z.free ∧ ∀ e, 0<P.length e) ∨
    (Fintype.card (Option M)=4 ∧ Fintype.card J=2 ∧
      (∑ e,P.length e)=∑ m,P.radius m ∧ Nonempty (Cross t P.tip P.radius)) := by
  by_cases small : ∀ c,Fintype.card (Z.Centres c)≤1
  · obtain ⟨inj,arms⟩ := h.uncollapsed small
    exact .inl ⟨inj,fun e => P.positive (arms e)⟩
  obtain ⟨c,large⟩ := not_forall.mp small
  have crowded : 2≤Fintype.card (Z.Centres c) := by omega
  obtain ⟨_,nj,nm,_⟩ := h.all_at crowded
  exact .inr ⟨nm,nj,P.bare_cost h crowded,P.shape h crowded⟩
end Fibres

end Oct.Bridge.Collapse
