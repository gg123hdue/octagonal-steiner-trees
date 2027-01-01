import BridgeCutLift
/-! A signed tree consisting of the component up to the first encountered marks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

open Finset

structure Part (A : Motion.Mesh V) (M : Type) where
  I : Type
  K : Type
  [finiteI : Fintype I]
  [finiteK : Fintype K]
  tree : Topology I K
  len : I ⊕ K → ℝ
  site : Node I K → A.Pt
  name : I → Option M

attribute [instance] Part.finiteI Part.finiteK

namespace Part
variable (P : Part A M)

def start := P.tree.outgoing none
def names := univ.image P.name
def weight := ∑ e, P.len e

theorem has (i : P.I) : P.name i ∈ P.names := mem_image_of_mem _ (mem_univ i)

def atom (s : ℝ) (c : Colour) (good : s*s = 1) : Topology Unit Empty where
  outgoing := {
    toFun := fun _ => .inl ()
    invFun := fun _ => none
    left_inv := by rintro (_|⟨j,b⟩);rfl;nomatch j
    right_inv := by rintro (m|j);cases m;rfl;nomatch j }
  depth := fun _ => 0
  step := by intro j;nomatch j
  sgn := fun _ => s
  unit := fun _ => good
  flip := by intro j;nomatch j
  colour := fun _ => c
  before := by intro j;nomatch j
  after := by intro j;nomatch j

def single (A : Motion.Mesh V) (s : ℝ) (c : Colour) (good : s*s=1) (r : ℝ)
    (x y : A.Pt) (i : Option M) : Part A M where
  I := Unit
  K := Empty
  tree := atom s c good
  len := fun _ => r
  site := fun k => match k with | none => x | some _ => y
  name := fun _ => i

variable (Q : Part A M) {s : ℝ} {c : Colour} (r : ℝ) (b : Join.Ready P.tree Q.tree s c)
    (z y : A.Pt)

def splice : Part A M where
  I := P.I ⊕ Q.I
  K := Option (P.K ⊕ Q.K)
  tree := Join.inside b
  len := Join.graft r P.len Q.len
  site := Join.points z y P.site Q.site
  name := Sum.elim P.name Q.name

@[simp] theorem splice_names : (P.splice Q r b z y).names = P.names ∪ Q.names := by
  ext i
  simp only [names,mem_image,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨a|a,h⟩
    · exact .inl ⟨a,h⟩
    · exact .inr ⟨a,h⟩
  · rintro (⟨a,h⟩|⟨a,h⟩)
    · exact ⟨.inl a,h⟩
    · exact ⟨.inr a,h⟩

@[simp] theorem splice_weight : (P.splice Q r b z y).weight = r + P.weight + Q.weight :=
  Join.loads r P.len Q.len

end Part

/-- Orient the retained component from the site at the start of the
incoming arm. The residue is a bound on the cost of attaching all
discarded descendants to *any* set containing the new frontier. -/
structure Front (T : Topology M J) (A : Motion.Mesh V) (a : Option M ↪ V)
    (p : V → XY) (t : ℝ) (l : M ⊕ J → ℝ) (g : Node M J → A.Pt)
    (x : Node M J) (u : Limb M J) (P : Part A M) : Prop where
  origin : P.site none = g x
  next : P.site (some P.start) = g u.root
  length : P.len P.start = l u.key
  sign : P.tree.sgn P.start = leaving T x u.key
  colour : P.tree.colour P.start = T.colour u.key
  arms : Beams P.tree A p t P.site P.len
  belongs : P.names ⊆ u.owners
  distinct : Function.Injective P.name
  ends : ∀ i, A.oct p (P.site (some (.inl i))) (g (leaf (P.name i))) = 0
  free : ∀ j i, 0 < A.oct p (P.site (joint j)) (g (leaf i))
  residue : ∀ S : Finset (Option M), P.names ⊆ S →
    cutPrice A p a (S ∪ u.owners) ≤ cutPrice A p a S + u.toll l - P.weight

end Oct.Bridge.Rooted
