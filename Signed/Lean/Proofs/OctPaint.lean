import OctListing
import OctUniform
import OctSymmetry

/-! Colouring an abstract trivalent tree by one smooth force triangle.
The root edge is directed from the first leaf to its junction.
Every other arm is oriented away from the root. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A : Finset X} {K : List (X × X)}
  {M J : Type} {f : Option M → X}

open Oct.Select Oct.Lattice Oct.Pressure

theorem distinct12 {n : ℕ} {u v w a b c : Vec} (h : SStar n u v w a b c) : u≠v := by
  intro e
  have p := h.below
  rw [← e,h.fst.value] at p
  exact (by norm_num : ¬(1:ℝ)<0) p

theorem reg_inj {n : ℕ} {d : Fan} (h : Regular n d) : Function.Injective d := by
  obtain ⟨_,_,_,s⟩ := h
  have a := distinct12 s
  have b := distinct12 s.rotate
  have c := distinct12 s.rotate.rotate
  intro x y
  fin_cases x <;> fin_cases y <;> simp [a,b,c,a.symm,b.symm,c.symm]

namespace Skeleton
variable (t : Skeleton M J)

def inks (e : M ⊕ J) : Bool :=
  match h : t.out.symm e with
  | none => false
  | some (j,_) => !(inks (.inr j))
termination_by t.depth e
decreasing_by
  rw [← t.out.apply_symm_apply e,h]
  exact t.step _ _

theorem first_ink : t.inks (t.out none) = false := by
  rw [inks,Equiv.symm_apply_apply]
theorem next_ink (j : J) (b : Bool) : t.inks (t.child j b) = !(t.inks (.inr j)) := by
  rw [child,inks,Equiv.symm_apply_apply]

def fan (u : M ⊕ J → Vec) (j : J) : Fan :=
  ![-u (.inr j),u (t.child j false),u (t.child j true)]

def Stars (n : ℕ) (u : M ⊕ J → Vec) := ∀ j, Regular n (t.fan u j)

def proper (c : M ⊕ J → Fin 3) :=
  (∀ j b, c (.inr j) ≠ c (t.child j b)) ∧
  (∀ j, c (t.child j true) ≠ c (t.child j false))

variable {t} {n : ℕ} {u : M ⊕ J → Vec} {a : J}

theorem down (h : t.Stars n u) {j k : J} {b : Bool} (e : t.child j b = .inr k) :
    Set.range (t.fan u k) = Set.range (-t.fan u j) := by
  apply (h j).matching (h k)
  cases b
  · exact ⟨1,0,show u (t.child j false) = -(-u (.inr k)) from by rw [e,neg_neg]⟩
  · exact ⟨2,0,show u (t.child j true) = -(-u (.inr k)) from by rw [e,neg_neg]⟩

theorem neg_range (d : Fan) (b : Bool) :
    Set.range (-(signed b ∘ d)) = Set.range (signed (!b) ∘ d) := by
  exact congrArg Set.range (funext (fun i => (signed_flip b (d i)).symm))

theorem align (h : t.Stars n u) (e : t.out none=.inr a) (k : J) :
    Set.range (t.fan u k) = Set.range (signed (!(t.inks (.inr k))) ∘ t.fan u a) := by
  suffices ∀ z : M ⊕ J, ∀ i : J, z=.inr i →
      Set.range (t.fan u i) = Set.range (signed (!(t.inks z)) ∘ t.fan u a) from
    this _ k rfl
  intro z
  induction z using t.node_induction with
  | base =>
    rintro i hi
    have eq := Sum.inr.inj (hi.symm.trans e)
    subst i
    rw [first_ink]
    rfl
  | next j b ih =>
    intro i hi
    rw [down h hi,next_ink]
    change Set.range (Neg.neg ∘ t.fan u j) = _
    rw [Set.range_comp,ih j rfl,← Set.range_comp]
    exact neg_range _ _

theorem describe (h : t.Stars n u) (e : t.out none=.inr a) (i : M ⊕ J) :
    ∃ k, u i = signed (t.inks i) (t.fan u a k) := by
  obtain ⟨_|⟨j,b⟩,rfl⟩ := t.out.surjective i
  · refine ⟨0,?_⟩
    rw [t.first_ink,e]
    exact (neg_neg _).symm
  · have p : u (t.child j b) ∈ Set.range (t.fan u j) := by
      cases b
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    rw [align h e] at p
    obtain ⟨k,hk⟩ := p
    refine ⟨k,?_⟩
    rw [t.next_ink]
    exact hk.symm

theorem paint (h : t.Stars n u) (e : t.out none=.inr a) :
    ∃ c, t.proper c ∧ ∀ i, u i = signed (t.inks i) (t.fan u a (c i)) := by
  choose c hc using describe h e
  refine ⟨c,⟨?_,?_⟩,hc⟩
  · intro j b he
    have p : -u (.inr j) = u (t.child j b) := by
      rw [hc (.inr j),hc (t.child j b),next_ink,signed_flip,he]
    cases b
    · exact absurd (reg_inj (h j) (a₁:=0) (a₂:=1) p) (by decide)
    · exact absurd (reg_inj (h j) (a₁:=0) (a₂:=2) p) (by decide)
  · intro j he
    have p : u (t.child j true) = u (t.child j false) := by
      rw [hc (t.child j true),hc (t.child j false),next_ink,next_ink,he]
    exact absurd (reg_inj (h j) (a₁:=2) (a₂:=1) p) (by decide)

end Skeleton
end Oct.Arbor
