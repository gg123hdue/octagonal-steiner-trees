import Finish
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

theorem eval_add (r s : R) (x y : F) : eval r s (x.add y) = eval r s x + eval r s y := by
  simp only [eval,value,F.add,Q.add]
  grind

theorem eval_diff (r s : R) (x y : F) : eval r s (x.sub y) = eval r s x - eval r s y := by
  simp only [eval,F.sub,eval_sub]
  grind

theorem eval_unit (r s : R) : eval r s cap = 28+4*r := by
  simp only [eval,value,cap,form]
  grind

/-- Scaled cost obtained by adding the arm lengths at every merge.
No hidden maximum depth. Branches store no cost history. -/
inductive Build (r s t : R) (k : Nat) : Branch → R → Prop where
  | leaf (i : Nat) (hi : i<3) (f : fits r s t (seedCell k i)) :
     Build r s t k (single i) 0
  | node {a b : Branch} {u v : R} (e : Nat)
     (left : Build r s t k a u) (right : Build r s t k b v)
     (orient : validPair a.col b.col = true) (step : e<6)
     (costs : Realizes r s (fork k a b e).tests)
     (weights : HasForces r t k (fork k a b e).out.rim) :
     Build r s t k (fork k a b e).out
       (u+v+eval r s (fork k a b e).x+eval r s (fork k a b e).y)

theorem conserved {k : Nat} {w : Branch} {length : R}
    (h : Build r s t k w length) :
    Reach r s t k w ∧
    length + eval r s w.credit = (w.rim.dirs.length : R) * (28+4*r) := by
  induction h with
  | leaf i hi f =>
    refine ⟨.leaf i hi f,?_⟩
    simp only [single,eval_unit,List.length_cons,List.length_nil]
    grind
  | @node a b u v e h g orient step costs weights ih ig =>
    refine ⟨.node e ih.1 ig.1 orient step costs weights,?_⟩
    have cnt : (fork k a b e).out.rim.dirs.length =
        a.rim.dirs.length + b.rim.dirs.length := by
      simp only [fork,mix,List.length_map,List.length_append]
    have d : (fork k a b e).out.credit =
        (a.credit.sub (fork k a b e).x).add (b.credit.sub (fork k a b e).y) := rfl
    have ha := ih.2
    have hb := ig.2
    rw [cnt,d,eval_add,eval_diff,eval_diff]
    grind


def admissibleBar (b : Bar) : List Atom :=
  [weak b.offset,weak b.offset.neg,weak b.availL,weak b.availR,strong b.price]
theorem closeBar {b : Bar}
    (f : Realizes r s (admissibleBar b)) (g : 0 ≤ eval r s b.gain) :
    Realizes r s b.tests := by
  intro a ha
  have m : a = weak b.gain ∨ a ∈ admissibleBar b := by
    simp only [Bar.tests,List.mem_cons,List.not_mem_nil,or_false] at ha
    simp only [admissibleBar,List.mem_cons,List.not_mem_nil,or_false]
    grind
  rcases m with m|m
  · subst a
    exact ⟨g,by simp [weak]⟩
  · exact f a m

def buildCost (r s : R) (k : Nat) (a b : Branch) (e : Nat) (u v : R) : R :=
  u + v + eval r s (bridge k a b e).price
def allowance (r : R) (a b : Branch) : R :=
  ((a.rim.dirs.length + b.rim.dirs.length : Nat) - (1:R)) * (28+4*r)
def Diagram (r s t : R) (k : Nat) (a b : Branch) (e : Nat) (u v : R) :=
  Build r s t k a u ∧ Build r s t k b v ∧
  Realizes r s (sPhase k) ∧ Eligible a b = true ∧ e<6 ∧ returns a b e = true ∧
  Realizes r s (admissibleBar (bridge k a b e))
theorem accounting {a b : Branch} {k e : Nat} {u v : R}
    (d : Diagram r s t k a b e u v) :
    eval r s (bridge k a b e).gain = allowance r a b - buildCost r s k a b e u v := by
  have c := (conserved d.1).2
  have c' := (conserved d.2.1).2
  have defg : (bridge k a b e).gain =
      ((a.credit.add b.credit).sub cap).sub (bridge k a b e).price := rfl
  unfold allowance buildCost
  rw [defg,eval_diff,eval_diff,eval_add,eval_unit]
  grind


theorem from_lock {a b : Branch} {k e : Nat} {u v : R}
    (lock : Locked r s t k) (d : Diagram r s t k a b e u v) :
    allowance r a b ≤ buildCost r s k a b e u v ∧
    (buildCost r s k a b e u v = allowance r a b →
       s=1 ∧ Pattern k a b e ∧ buildCost r s k a b e u v = 5 * (28+4*r)) := by
  have acct := accounting d
  have h : 0 ≤ eval r s (bridge k a b e).gain → Rigid r s k a b e := by
    intro ok
    obtain ⟨l,m,ph,el,step,arc,cf⟩ := d
    exact lock a b e ⟨(conserved l).1,(conserved m).1,ph,el,step,arc,closeBar cf ok⟩
  constructor
  · apply Classical.byContradiction
    intro hx
    have q := (h (by grind)).2.1
    grind
  · intro equality
    obtain ⟨h₁,_,p⟩ := h (by grind)
    refine ⟨h₁,p,?_⟩
    rw [equality,allowance,p.2.1,p.2.2.1]
    grind

end Disk
