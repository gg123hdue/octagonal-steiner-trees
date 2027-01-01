import Ears
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

set_option linter.unusedSectionVars false

def Boxed (r s t : R) (tbl : List Box) (w : Branch) :=
  ∃ a ∈ tbl, a.br = w ∧ fits r s t a

def sweep (p : List Atom → Nat → Bool) : List (List Atom) → Nat → Bool
  | [], _ => true
  | v::tail, n => p v (n%17179869184) && sweep p tail (n/17179869184)
theorem sweep_sound {p : List Atom → Nat → Bool} {Y : List (List Atom)} {i : Nat}
    {xs : List Atom} (h : sweep p Y i = true) (m : xs ∈ Y) : ∃ j, p xs j = true := by
  induction Y generalizing i with
  | nil => contradiction
  | cons a l ih =>
    simp only [sweep,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with e|e
    · exact ⟨_,e.symm ▸ h.1⟩
    · exact ih h.2 e

inductive Action where
  | bad (h : Nat)
  | pressure (h : Nat)
  | give (idx sh ft : Nat)
  deriving Repr

/-- No case is silently truncated. All allowed splittings of the integral
number of turns are checked, even if the hint stream is exhausted. -/
def Action.valid (k : Nat) (all : List Box) (L R : Box) (e : Nat) (a : Action) : Bool :=
  let choices := demandTests k (fork k L.br R.br e).out.rim
  match a with
  | .bad h => deadShift k L R e h
  | .pressure h => sweep (fun v g => exclude (prevFt L R ++ v) g) choices h
  | .give idx sh ft =>
    match all[idx]? with
    | none => false
    | some w =>
      decide (w.br = (fork k L.br R.br e).out) &&
      enclose (shTest k L R e) w.sh sh &&
      sweep (fun v g => enclose (prevFt L R ++ v) w.ft g) choices ft

def HasForces (r t : R) (k : Nat) (z : Rim) :=
   ∃ v ∈ demandTests k z, Realizes r t v

theorem Action.sound {k e : Nat} {all : List Box} {L M : Box}
    (hr : r*r=2) (hp : 0≤r)
    (a : Action) (ok : a.valid k all L M e = true)
    (hx : Realizes r s (shTest k L M e))
    (hy : Realizes r t (prevFt L M))
    (hf : HasForces r t k (fork k L.br M.br e).out.rim) :
    Boxed r s t all (fork k L.br M.br e).out := by
  obtain ⟨f,fe,fh⟩ := hf
  cases a with
  | bad h =>
    exact False.elim (exclude_sound hr hp (xs:=shTest k L M e) (hint:=h) ok hx)
  | pressure h =>
    simp only [valid] at ok
    obtain ⟨j,v⟩ := sweep_sound ok fe
    exact False.elim (exclude_sound hr hp v (combine hy fh))
  | give i sh ft =>
    simp only [valid] at ok
    split at ok
    · contradiction
    next w idx =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨j,v⟩ := sweep_sound ok.2 fe
      exact ⟨w,List.mem_of_getElem? idx,ok.1.1,
        enclose_sound hr hp ok.1.2 hx, enclose_sound hr hp v (combine hy fh)⟩

def verifyLink (k : Nat) (all : List Box) (L R : Box) (actions : List Action) :=
  [0,1,2,3,4,5].all (fun e => ((actions[e]?).getD (.bad 0)).valid k all L R e)
def verifyLinks (k : Nat) (all : List Box) : Links → List (List Action) → Bool
  | [], _ => true
  | (x,y)::xs, h::hs => verifyLink k all x y h && verifyLinks k all xs hs
  | _::_, [] => false

def Complete (k : Nat) (all : List Box) (ps : Links) : Prop :=
    ∀ x y : Box, (x,y) ∈ ps → ∀ e < 6, ∃ a : Action, a.valid k all x y e = true

theorem complete_cert {k : Nat} {all : List Box} {ps : Links} (H : List (List Action))
    (ok : verifyLinks k all ps H = true) : Complete k all ps := by
  intro x y m e h
  induction ps generalizing H with
  | nil => contradiction
  | cons a ps ih =>
    rcases a with ⟨l,r⟩
    cases H with
    | nil => contradiction
    | cons j js =>
      simp only [verifyLinks,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp m with h₁|h₁
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
        have hv := ok.1
        unfold verifyLink at hv
        apply Exists.intro _
        apply List.all_eq_true.mp hv e
        simp
        omega
      · exact ih _ ok.2 h₁

theorem complete_union {k : Nat} {all : List Box} {as bs : Links}
    (p : Complete k all as) (q : Complete k all bs) : Complete k all (as++bs) := by
  intro x y h
  rcases List.mem_append.mp h with m|m
  · exact p x y m
  · exact q x y m

end Disk
