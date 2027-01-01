import BridgeNeighbour
import MotionTree
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! Exact directed cut counts for fibres in a rooted signed trivalent tree. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

open Classical

/-- Vertices are assigned their intrinsic classes after contraction.
Coincidence of developed coordinates alone is not identification. -/
structure Fibres (M J C : Type) where
  T : Oct.Motion.Tree M J
  mark : Option M → C
  free : J → C
  distinct : Function.Injective mark

variable {M J C : Type}
namespace Fibres
variable (Z : Fibres M J C)

def dst : M ⊕ J → C
  | .inl m => Z.mark (some m)
  | .inr j => Z.free j

def src (e : M ⊕ J) : C :=
  match Z.T.outgoing.symm e with
  | none => Z.mark none
  | some (j,_) => Z.free j

def incident (c : C) (e : M ⊕ J) : Prop :=
  (Z.src e=c ∧ Z.dst e≠c) ∨ (Z.dst e=c ∧ Z.src e≠c)
def inward (c : C) (e : M ⊕ J) : Prop := Z.dst e=c ∧ Z.src e≠c

abbrev Arm (c : C) := {e : M ⊕ J // Z.incident c e}
abbrev Centres (c : C) := {j : J // Z.free j=c}
abbrev Labels (c : C) := {x : Option M // Z.mark x=c}
abbrev Entering (c : C) := {e : M ⊕ J // Z.inward c e}

def flag (p : Prop) : ℕ := if p then 1 else 0
theorem flags {A : Type} [Fintype A] (p : A → Prop) :
    (∑ a, flag (p a)) = Fintype.card {a // p a} := by
  rw [Fintype.card_subtype];simp [flag,Finset.sum_boole]

theorem edge_count (c : C) (e : M ⊕ J) :
    flag (Z.incident c e) + flag (Z.dst e=c) =
      flag (Z.src e=c) + 2*flag (Z.inward c e) := by
  by_cases u : Z.src e=c <;> by_cases v : Z.dst e=c <;> simp [incident,inward,u,v,flag]

variable [Fintype M] [Fintype J]

theorem src_count (c : C) :
    (∑ e, flag (Z.src e=c)) = flag (Z.mark none=c) + 2*Fintype.card (Z.Centres c) := by
  rw [← Equiv.sum_comp Z.T.outgoing, Fintype.sum_option,Fintype.sum_prod_type]
  simp only [src,Equiv.symm_apply_apply,Fintype.sum_bool,Finset.sum_add_distrib,two_mul]
  rw [flags]

theorem dst_count (c : C) :
    (∑ e, flag (Z.dst e=c)) + flag (Z.mark none=c) =
      Fintype.card (Z.Labels c) + Fintype.card (Z.Centres c) := by
  have h : (∑ m,flag (Z.mark m=c))=Fintype.card (Z.Labels c) :=
    flags (fun m => Z.mark m=c)
  rw [Fintype.sum_option] at h
  rw [Fintype.sum_sum_type,←h]
  simp only [dst,flags]
  ac_rfl

theorem degree (c : C) :
    Fintype.card (Z.Arm c)+Fintype.card (Z.Labels c) =
      Fintype.card (Z.Centres c)+2*(Fintype.card (Z.Entering c)+flag (Z.mark none=c)) := by
  have e := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun i _ => Z.edge_count c i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Z.src_count,flags (Z.incident c),flags (Z.inward c)] at e
  change Fintype.card (Z.Arm c) + (∑ e,flag (Z.dst e=c)) =
    flag (Z.mark none=c) + 2*Fintype.card (Z.Centres c) + 2*Fintype.card (Z.Entering c) at e
  have d := Z.dst_count c
  omega
end Fibres

namespace Fibres
variable [Fintype M] [Fintype J] {Z : Fibres M J C} {c : C}

theorem support (z : Nonempty (Z.Centres c)) :
    1≤Fintype.card (Z.Entering c)+flag (Z.mark none=c) := by
  by_cases eq : Z.mark none=c
  · simp [flag,eq]
  obtain ⟨⟨j,h⟩⟩ := z
  let S := Finset.univ.filter (fun j : J => Z.free j=c)
  have w : S.Nonempty := ⟨j,by simp [S,h]⟩
  obtain ⟨a,ha,hm⟩ := S.exists_min_image (fun j => Z.T.depth (.inr j)) w
  have f : Z.dst (.inr a)=c := (Finset.mem_filter.mp ha).2
  have g : Z.src (.inr a)≠c := by
    unfold src
    cases he : Z.T.outgoing.symm (.inr a) with
    | none => exact eq
    | some y =>
      obtain ⟨b,k⟩ := y
      intro h
      have deep := Z.T.parent_lt he
      have small : Z.T.depth (.inr a)≤Z.T.depth (.inr b) := hm b (by simp [S,h])
      omega
  have pos : 0 < Fintype.card (Z.Entering c) := Fintype.card_pos_iff.mpr ⟨⟨.inr a,f,g⟩⟩
  omega

omit [Fintype J] in
theorem few (Z : Fibres M J C) (c : C) :
    Fintype.card (Z.Labels c) ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  intro p q
  exact Subtype.ext (Z.distinct (p.property.trans q.property.symm))

/-- At least k+1 positive arms if a mark is present, and at least k+2
otherwise. No connectedness of the contracted fibre is needed here. -/
theorem lower (z : Nonempty (Z.Centres c)) :
    Fintype.card (Z.Centres c)+2 ≤ Fintype.card (Z.Arm c)+Fintype.card (Z.Labels c) := by
  have h := Z.degree c
  have w := support z
  omega

def Leaves (Z : Fibres M J C) : Prop :=
  ∀ m : Option M, Fintype.card (Z.Arm (Z.mark m)) ≤ 1

theorem Leaves.avoid (h : Z.Leaves) (m : Option M) (j : J) : Z.free j≠Z.mark m := by
  intro f
  have pos : 0<Fintype.card (Z.Centres (Z.mark m)) :=
    Fintype.card_pos_iff.mpr ⟨⟨j,f⟩⟩
  have q := lower (Z:=Z) (c:=Z.mark m) ⟨⟨j,f⟩⟩
  have a := h m
  have b := Z.few (Z.mark m)
  omega

theorem Leaves.degree (h : Z.Leaves) (z : Nonempty (Z.Centres c)) :
    Fintype.card (Z.Centres c)+2 ≤ Fintype.card (Z.Arm c) := by
  have q := lower z
  obtain ⟨⟨j,f⟩⟩ := z
  have zer : Fintype.card (Z.Labels c)=0 := by
    by_contra hn
    obtain ⟨⟨m,v⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
    exact h.avoid m j (f.trans v.symm)
  omega
end Fibres

namespace Fibres
variable [Fintype M] [Fintype J] {Z : Fibres M J C} {c : C}

theorem Leaves.mark (h : Z.Leaves) (m : M) : Z.src (.inl m)≠Z.dst (.inl m) := by
  unfold src
  cases he : Z.T.outgoing.symm (.inl m) with
  | none => intro eq;cases Z.distinct (show Z.mark none=Z.mark (some m) from eq)
  | some p => exact h.avoid (some m) p.1

theorem Leaves.root (h : Z.Leaves) : Z.mark none ≠ Z.dst (Z.T.outgoing none) := by
  cases e : Z.T.outgoing none with
  | inl m => intro eq;cases Z.distinct (show Z.mark none=Z.mark (some m) from eq)
  | inr j => exact (h.avoid none j).symm
end Fibres

end Oct.Bridge.Collapse
