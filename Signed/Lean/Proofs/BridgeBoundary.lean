import BridgeBuild
/- Split a single cyclic triangulation at the chosen interior edge.
At the zero endpoint pressure data are unnecessary. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

variable {k : Nat} {G : Geometry r t k} {x y : Tree R}

theorem consecutive_run {g : Nat → Idx} {i n : Nat}
    (h : ∀ j, i≤j → j+1<i+n → Adjacent (g j) (g (j+1))) :
    Tree.Consecutive (run g i n) := by
  induction n generalizing i with
  | zero =>
    intro a b c d he
    have eq := congrArg List.length he
    simp at eq
  | succ n ih =>
    intro a b c d he
    rw [run_next] at he
    cases a with
    | nil =>
      cases n with
      | zero => simp at he
      | succ n =>
        rw [run_next] at he
        simp only [List.nil_append,List.cons.injEq] at he
        rw [←he.1,←he.2.1]
        exact h i (by omega) (by omega)
    | cons v a =>
      have q := (List.cons.inj he).2
      exact ih (i:=i+1) (by intro j l u;exact h j (by omega) (by omega)) a b c d q

structure Read (G : Geometry r t k) (x y : Tree R) : Prop where
  size : G.M.m = x.count+y.count
  sites : x.labels++y.labels=run G.M.label 1 (x.count+y.count)
  rays : x.heads true++y.heads false=run G.dir 1 (x.count+y.count)
  turns : x.turns++(x.leave+y.enter)::y.turns=run G.angle 1 (x.count+y.count-1)

theorem Read.split (p : Read G x y) :
    Segment G true x 1 ∧ Segment G false y (1+x.count) := by
  have a := x.count_pos
  have b := y.count_pos
  have h := p.size
  obtain ⟨l,u⟩ := split_run p.sites rfl
  obtain ⟨d,e⟩ := split_run p.rays (x.heads_count true)
  obtain ⟨i,_,j⟩ := split_gap p.turns x.turns_length a b
  exact ⟨⟨by omega,by omega,by omega,l,d,i⟩,⟨by omega,by omega,by omega,u,e,j⟩⟩

theorem Read.rim (p : Read G x y) :
    Tree.Consecutive (x.labels++y.labels) ∧ Adjacent y.finish x.start := by
  have n := p.size
  constructor
  · rw [p.sites]
    apply consecutive_run
    intro j lo hi
    apply G.M.spoke
    rw [G.shape j lo (by omega),nextAt,ite_eq_right (by omega)]
    simp
  · have a := (Tree.travel p.split.1.vertices true).1
    have b := (Tree.travel p.split.2.vertices false).2.1
    rw [show 1+x.count+y.count-1=G.M.m by omega] at b
    have g := x.count_pos
    rw [b,a]
    apply G.M.spoke
    rw [G.shape G.M.m (by omega) (by omega),nextAt,ite_eq_left rfl]
    simp

inductive Boundary (r t : R) (k : Nat) (x y : Tree R) : Prop where
  | endpoint (mode : k<4) (adj : Tree.Consecutive (x.labels++y.labels))
      (back : Adjacent y.finish x.start)
  | generic (G : Geometry r t k) (h : Read G x y)

theorem Boundary.blocks (p : Boundary r t k x y) :
    Tree.Consecutive (x.labels++y.labels) ∧ Adjacent y.finish x.start ∧
    Covered r t k true x ∧ Covered r t k false y := by
  cases p with
  | endpoint h p q => exact ⟨p,q,.inl h,.inl h⟩
  | generic G h => exact ⟨h.rim.1,h.rim.2,.inr ⟨G,1,h.split.1⟩,
      .inr ⟨G,1+x.count,h.split.2⟩⟩

end Oct.Bridge
