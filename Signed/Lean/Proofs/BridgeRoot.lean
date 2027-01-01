import MotionNetwork
/-! An intrinsic topological edge is named by its incoming endpoint. Its physical orientation may later be reversed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

abbrev Topology (M J : Type) := Motion.Tree M J
abbrev Node (M J : Type) := Motion.Tree.Node M J

variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}

def leaf : Option M → Node M J
  | none => none
  | some i => some (.inl i)

def joint (j : J) : Node M J := some (.inr j)
def paint (T : Topology M J) (τ : Colour ≃ Colour) (e : M ⊕ J) := (τ (T.colour e)).val

def Across (T : Topology M J) (e : M ⊕ J) (x y : Node M J) : Prop :=
  (x = some e ∧ y = T.parent e) ∨ (x = T.parent e ∧ y = some e)

theorem Across.rev {e : M ⊕ J} {x y : Node M J} (a : Across T e x y) :
    Across T e y x := by unfold Across at *;tauto

inductive Limb (M J : Type) where
  | tip (e : M ⊕ J) (i : Option M)
  | fork (e : M ⊕ J) (j : J) (l r : Limb M J)

namespace Limb

def key : Limb M J → M ⊕ J
  | .tip e _ | .fork e .. => e
def root : Limb M J → Node M J
  | .tip _ i => leaf i
  | .fork _ j _ _ => joint j
def marks : Limb M J → List (Option M)
  | .tip _ i => [i]
  | .fork _ _ l v => l.marks ++ v.marks
/-- Internal edges, excluding the link out of the limb. -/
def edges : Limb M J → List (M ⊕ J)
  | .tip .. => []
  | .fork _ _ l v => l.key :: v.key :: (l.edges ++ v.edges)

def all (x : Limb M J) := x.key :: x.edges
def full (x y : Limb M J) := x.all ++ y.edges

theorem positive (x : Limb M J) : 0 < x.marks.length := by
  induction x with
  | tip => simp [marks]
  | fork _ _ _ _ ih _ => rw [marks,List.length_append];omega
end Limb

def Cyclic (T : Topology M J) (τ : Colour ≃ Colour) (e a b : M ⊕ J) :=
  paint T τ a = (paint T τ e+1)%3 ∧ paint T τ b = (paint T τ e+2)%3

theorem Cyclic.rotate {e a b : M ⊕ J} (p : Cyclic T τ e a b) : Cyclic T τ a b e := by
  have h : paint T τ e < 3 := (τ (T.colour e)).isLt
  unfold Cyclic at *
  omega

theorem order (T : Topology M J) (τ : Colour ≃ Colour) (j : J) :
    ∃ b, Cyclic T τ (.inr j) (T.child j b) (T.child j (!b)) := by
  have ab : paint T τ (.inr j) ≠ paint T τ (T.child j false) :=
    fun e => T.before j false (τ.injective (Fin.ext e))
  have ac : paint T τ (.inr j) ≠ paint T τ (T.child j true) :=
    fun e => T.before j true (τ.injective (Fin.ext e))
  have cb : paint T τ (T.child j true) ≠ paint T τ (T.child j false) :=
    fun e => T.after j (τ.injective (Fin.ext e))
  have a : paint T τ (.inr j) < 3 := (τ _).isLt
  have b : paint T τ (T.child j false) < 3 := (τ _).isLt
  have c : paint T τ (T.child j true) < 3 := (τ _).isLt
  by_cases h : paint T τ (T.child j false)=(paint T τ (.inr j)+1)%3
  · exact ⟨false,h,by simp only [Bool.not_false];omega⟩
  · exact ⟨true,by omega,by simp only [Bool.not_true];omega⟩

inductive Track (T : Topology M J) (τ : Colour ≃ Colour) : Node M J → Limb M J → Prop where
  | tip {e : M ⊕ J} {i : Option M} {z : Node M J} (link : Across T e (leaf i) z) :
      Track T τ z (.tip e i)
  | fork {e : M ⊕ J} {j : J} {l v : Limb M J} {z : Node M J}
      (link : Across T e (joint j) z) (cycle : Cyclic T τ e l.key v.key)
      (left : Track T τ (joint j) l) (right : Track T τ (joint j) v) :
      Track T τ z (.fork e j l v)

theorem Track.link {x : Limb M J} {z : Node M J} (p : Track T τ z x) :
    Across T x.key x.root z := by cases p with
  | tip a => exact a
  | fork a _ _ _ => exact a

inductive Down (T : Topology M J) (τ : Colour ≃ Colour) : Limb M J → Prop where
  | tip (i : M) : Down T τ (.tip (.inl i) (some i))
  | fork {j : J} {l v : Limb M J} (b : Bool)
      (left : Down T τ l) (right : Down T τ v)
      (first : l.key = T.child j b) (last : v.key = T.child j (!b))
      (cycle : Cyclic T τ (.inr j) l.key v.key) :
      Down T τ (.fork (.inr j) j l v)

theorem Down.vertex {x : Limb M J} (h : Down T τ x) : x.root = some x.key := by
  cases h <;> rfl

theorem Down.track {x : Limb M J} (h : Down T τ x) : Track T τ (T.parent x.key) x := by
  induction h with
  | tip => exact .tip (.inl ⟨rfl,rfl⟩)
  | @fork j l v b hl hr first last cycle ih ig =>
    rw [first] at ih
    rw [last] at ig
    simp only [Motion.Tree.parent,Motion.Tree.child,Equiv.symm_apply_apply,Option.map_some] at ih ig
    exact .fork (.inl ⟨rfl,rfl⟩) cycle ih ig

variable [Fintype M] [Fintype J]

theorem downward (T : Topology M J) (τ : Colour ≃ Colour) (e : M ⊕ J) :
    ∃ x, Down T τ x ∧ x.key=e := by
  let d := Finset.univ.sup T.depth
  have bd (a : M ⊕ J) : T.depth a ≤ d := Finset.le_sup (Finset.mem_univ a)
  suffices ∀ n : ℕ, ∀ a, d < T.depth a + n → ∃ x, Down T τ x ∧ x.key=a from
    this (d+1) e (by omega)
  intro n
  induction n with
  | zero => intro a h;have := bd a;omega
  | succ n ih =>
    intro a h
    cases a with
    | inl i => exact ⟨_,.tip i,rfl⟩
    | inr j =>
      obtain ⟨b,ccw⟩ := order T τ j
      have step (v : Bool) : d < T.depth (T.child j v) + n := by
        have lt : T.depth (.inr j) < T.depth (T.child j v) := T.step _ _
        omega
      obtain ⟨l,hl,u⟩ := ih _ (step b)
      obtain ⟨r,hr,v⟩ := ih _ (step (!b))
      exact ⟨_,.fork b hl hr u v (by rw [u,v];exact ccw),rfl⟩

end Oct.Bridge.Rooted
