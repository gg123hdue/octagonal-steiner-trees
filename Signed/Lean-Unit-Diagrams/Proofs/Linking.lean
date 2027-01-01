import Certificate
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}


set_option linter.unusedSectionVars false

/-- The inductive system is independent of all tables, and has no bound
on word length, depth, number of children processed, or total turns.
A single choice of the two real parameters must work throughout. -/
inductive Reach (r s t : R) (k : Nat) : Branch → Prop where
  | leaf (i : Nat) (hi : i<3) (f : fits r s t (seedCell k i)) :
     Reach r s t k (single i)
  | node {a b : Branch} (e : Nat) (left : Reach r s t k a) (right : Reach r s t k b)
     (orient : validPair a.col b.col = true) (step : e<6)
     (costs : Realizes r s (fork k a b e).tests)
     (weights : HasForces r t k (fork k a b e).out.rim) :
     Reach r s t k (fork k a b e).out

theorem possibilities {k e : Nat} {x y : Box}
    (hr : r*r=2) (hp : 0≤r)
    (valid : validPair x.br.col y.br.col = true) (lt : e<6)
    (hs : Realizes r s (prevSh k x y))
    (ht : Realizes r t (prevFt x y))
    (hw : Realizes r s (shTest k x y e)) :
    Possible k x y := by
  refine ⟨valid,?_⟩
  intro hint bad
  unfold deadAll at bad
  split at bad
  · unfold deadPair at bad
    split at bad
    · exact exclude_sound hr hp bad hs
    · exact exclude_sound hr hp bad ht
  · simp only [Bool.and_eq_true] at bad
    obtain ⟨⟨⟨⟨⟨b0,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩ := bad
    have h : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
    unfold deadShift at b0 b1 b2 b3 b4 b5
    rcases h with h | h | h | h | h | h <;> subst e
    · exact exclude_sound hr hp b0 hw
    · exact exclude_sound hr hp b1 hw
    · exact exclude_sound hr hp b2 hw
    · exact exclude_sound hr hp b3 hw
    · exact exclude_sound hr hp b4 hw
    · exact exclude_sound hr hp b5 hw

def Seeds (k : Nat) (tbl : List Box) : Prop :=
  ∀ i < 3, seedCell k i ∈ tbl
def Closed (r s t : R) (k : Nat) (tbl : List Box) : Prop :=
  ∀ a : Branch, Reach r s t k a → Boxed r s t tbl a

theorem reachable_boxed {k : Nat} {tbl : List Box} {ps : Links}
    (hr : r*r=2) (hp : 0≤r) (ph : Realizes r s (sPhase k))
    (seeds : Seeds k tbl) (p : Thin k tbl tbl ps) (q : Complete k tbl ps) :
    Closed r s t k tbl := by
  intro w h
  induction h with
  | leaf i hi f => exact ⟨seedCell k i,seeds i hi,rfl,f⟩
  | @node a b e l g v z costs wt hl hg =>
    obtain ⟨x,mx,rfl,hx⟩ := hl
    obtain ⟨y,my,rfl,hy⟩ := hg
    have hs : Realizes r s (prevSh k x y) :=
      combine (combine (Span.gives hx.1) (Span.gives hy.1)) ph
    have ht : Realizes r t (prevFt x y) :=
      combine (Span.gives hx.2) (Span.gives hy.2)
    have hw : Realizes r s (shTest k x y e) := combine hs costs
    obtain ⟨a,ha⟩ := q x y (p x mx y my (possibilities hr hp v z hs ht hw)) e z
    exact Action.sound hr hp a ha hw ht wt

end Disk
