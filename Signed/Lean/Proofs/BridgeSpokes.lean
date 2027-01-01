import BridgeCapacity
import BridgeFans
/- A labelled block of an arbitrary positive lattice triangulation.
See Mesh. No injectivity of the developed vertices is imposed. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

def wedge (a b : Idx) : Int := a.a*b.b-a.b*b.a

/-- A face is determined by the geometric sides and signed area. -/
theorem elementary {a b c : Idx} (h : Adjacent a b) (p : Adjacent a c)
    (q : Adjacent b c) (e : wedge (b.sub a) (c.sub a)=1) :
    stepCode (c.sub a)=(stepCode (b.sub a)+1)%6 := by
  have discr (i j : Nat) (hi : i<6) (hj : j<6) :
      wedge (side i) (side j)=1 →
      stepCode (side j)=(stepCode (side i)+1)%6 ∨
        ¬(side (stepCode ((side j).sub (side i)))=(side j).sub (side i)) := by
    have u : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    have v : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases u with u|u|u|u|u|u <;> subst i <;>
      rcases v with v|v|v|v|v|v <;> subst j <;> decide +kernel
  have eq : side (stepCode (c.sub b))=c.sub b := (actual_step q true).2
  have diff : c.sub b = (c.sub a).sub (b.sub a) := by simp [Idx.sub];grind
  obtain ⟨i,hi,hab⟩ := h
  obtain ⟨j,hj,hac⟩ := p
  rw [diff,hac,hab] at eq
  rw [hab,hac] at e ⊢
  rcases discr i j hi hj e with d|d
  · exact d
  · exact False.elim (d eq)

def successive (xs : List Nat) (a b : Nat) := ∃ p q, xs=p++a::b::q

/-- The mark keys are 1,...,m. The two exterior neighbours can have
distinct keys even when they represent the same outside vertex. The star
is listed counterclockwise, from the forward to the backward edge. -/
structure Mesh (r : R) where
  m : Nat
  base : Nat
  label : Nat → Idx
  star : Nat → List Nat
  w : Nat → Nat → R
  symm : ∀ i j, w i j=w j i
  pressure : Cap r m w
  spoke : ∀ i, ∀ j∈star i, Adjacent (label i) (label j)
  face : ∀ i a b, successive (star i) a b →
    Adjacent (label a) (label b) ∧
    wedge ((label a).sub (label i)) ((label b).sub (label i))=1
  /-- An edge has a unique incident triangle on a specified side.
  This is a statement about labels, not their planar images. -/
  third : ∀ i j a b, i<j → successive (star i) j a → successive (star j) b i → a=b

variable {M : Mesh r}
def Mesh.code (M : Mesh r) (i j : Nat) :=
  stepCode ((M.label j).sub (M.label i))
theorem Mesh.range (M : Mesh r) (i j : Nat) : M.code i j < 6 := by
  unfold Mesh.code stepCode;split <;> grind

theorem Mesh.nextRay (M : Mesh r) {i a b : Nat} (h : successive (M.star i) a b) :
    M.code i b=(M.code i a+1)%6 := by
  obtain ⟨q,e⟩ := M.face i a b h
  obtain ⟨v,u,h⟩ := h
  exact elementary (M.spoke i a (by rw [h];simp)) (M.spoke i b (by rw [h];simp)) q e

theorem Mesh.reverse (M : Mesh r) {i j : Nat} (h : j∈M.star i) :
    M.code j i = reverseSide (M.code i j) := turn_step (M.spoke i j h) true

theorem Mesh.opposite (M : Mesh r) {i j : Nat} (h : j∈M.star i) (k : Nat) :
    sect k (M.code j i)=(sect k (M.code i j)+4)%8 := by
  rw [M.reverse h]
  have h' := M.range i j
  have u : M.code i j=0 ∨ M.code i j=1 ∨ M.code i j=2 ∨ M.code i j=3 ∨
      M.code i j=4 ∨ M.code i j=5 := by omega
  rcases u with q|q|q|q|q|q <;> rw [q] <;> simp [sect,reverseSide] <;> omega

/-- The eight actual supporting vectors of the octagon. -/
def normal (r : R) (g : Nat) : Pt R :=
  let q := r-1
  match g with
  | 0 => ⟨1,q⟩
  | 1 => ⟨q,1⟩
  | 2 => ⟨-q,1⟩
  | 3 => ⟨-1,q⟩
  | 4 => ⟨-1,-q⟩
  | 5 => ⟨-q,-1⟩
  | 6 => ⟨q,-1⟩
  | _ => ⟨1,-q⟩
theorem normal_eq (r : R) (g : Nat) :
    normVec r (heading g) = normal r g := by
  match g with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 =>
    apply Pt.eq <;> simp [heading,normVec,normal,value,Q.neg] <;> grind

theorem normal_rev (r : R) (g : Nat) (h : g<8) :
    normal r ((g+4)%8) = (normal r g).rev := by
  have e : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases e with u|u|u|u|u|u|u|u <;> subst g <;>
    apply Pt.eq <;> simp [normal,Pt.rev] <;> grind

def Mesh.pull (M : Mesh r) (k i j : Nat) :=
  (normal r (sect k (M.code i j))).scale (M.w i j)
theorem Mesh.pull_rev (M : Mesh r) {i j : Nat} (h : j∈M.star i) (k : Nat) :
    M.pull k j i = (M.pull k i j).rev := by
  rw [Mesh.pull,Mesh.pull,M.opposite h k,normal_rev _ _ (by unfold sect;omega),M.symm i j]
  apply Pt.eq <;> simp only [Pt.rev,Pt.scale] <;> grind

def Mesh.sum (M : Mesh r) (k i : Nat) : List Nat → Pt R
  | [] => origin
  | j::xs => (M.pull k i j).plus (M.sum k i xs)
theorem Mesh.sum_last (M : Mesh r) (k i j : Nat) (xs : List Nat) :
    M.sum k i (xs++[j])=(M.sum k i xs).plus (M.pull k i j) := by
  induction xs with
  | nil => apply Pt.eq <;> simp [Mesh.sum,origin,Pt.plus] <;> grind
  | cons x xs ih =>
    simp only [List.cons_append,Mesh.sum,ih]
    apply Pt.eq <;> simp only [Pt.plus] <;> grind

def support (r t : R) (d : Nat) : Pt R :=
  let a : Pt R := ⟨1,t⟩
  let b : Pt R := ⟨t-2+r,-1⟩
  let c := (a.plus b).rev
  match d with
  | 0 => a
  | 3 => c
  | 6 => b
  | 4 => a.rev
  | 7 => c.rev
  | _ => b.rev

theorem eval_load (r t : R) (d : Nat) :
    ev r t (firstLoad d) = (support r t d).scale 40 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 =>
    apply Pt.eq <;>
      simp only [firstLoad,support,ev_rev,ev_add] <;>
      simp only [ev,eval,value,form,
        Pt.scale,Pt.rev,Pt.plus] <;> grind

end Oct.Bridge
