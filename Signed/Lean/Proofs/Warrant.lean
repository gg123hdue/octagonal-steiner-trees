import Sign
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

def Realizes (r s : R) (xs : List Atom) : Prop := ∀ x ∈ xs, Atom.holds r s x
def Span.accepts (r s : R) (v : Span) := 0 ≤ eval r s v.lo ∧ eval r s v.hi ≤ 0
def Span.rows (v : Span) : List Atom := [weak v.lo,weak v.hi.neg]
theorem Span.gives {v : Span} (ok : v.accepts r s) : Realizes r s v.rows := by
  simp only [Realizes,rows,List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl|rfl)
  · exact ⟨ok.1,by simp [weak]⟩
  · refine ⟨?_,by simp [weak]⟩
    simp only [weak,eval_opposite]
    have hc := ok.2
    grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem combine {a b : List Atom} (p : Realizes r s a) (q : Realizes r s b) :
    Realizes r s (a++b) := by
  intro x h
  rcases List.mem_append.mp h with v|v
  · exact p x v
  · exact q x v

def readAtom (xs : List Atom) (j : Nat) : Atom := xs[j]?.getD (weak zero)
theorem read_sound {xs : List Atom} (ok : Realizes r s xs) (j : Nat) :
    Atom.holds r s (readAtom xs j) := by
  unfold readAtom
  cases h : xs[j]? with
  | some y => exact ok y (List.mem_of_getElem? h)
  | none =>
    change Atom.holds r s (weak zero)
    simp [Atom.holds,weak,zero,form,eval,value]
    grind
def exclude (xs : List Atom) (hint : Nat) : Bool :=
  clash (readAtom xs (hint%256)) (readAtom xs (hint/256))
theorem exclude_sound (hr : r*r=2) (hp : 0≤r) {xs : List Atom} {hint : Nat}
    (x : exclude xs hint = true) (ok : Realizes r s xs) : False :=
  clash_sound r s hr hp x (read_sound ok _) (read_sound ok _)

/-- A pointer to an identical bound or a separating pair after negating it. -/
def derives (xs : List Atom) (f : F) (hint : Nat) : Bool :=
  if hint < 256 then decide ((readAtom xs hint).f = f)
  else exclude (strong f.neg :: xs) (hint-256)
theorem derives_sound (hr : r*r=2) (hp : 0≤r) {xs : List Atom} {hint : Nat} {f : F}
    (x : derives xs f hint = true) (ok : Realizes r s xs) : 0 ≤ eval r s f := by
  unfold derives at x
  split at x
  · rw [←_root_.of_decide_eq_true x]
    exact (read_sound ok hint).1
  · apply Classical.byContradiction
    intro h
    apply exclude_sound hr hp x (s:=s)
    intro v hv
    rcases List.mem_cons.mp hv with a|a
    · subst v
      simp only [Atom.holds,strong,eval_opposite]
      grind
    · exact ok v a

def enclose (xs : List Atom) (w : Span) (hint : Nat) : Bool :=
  derives xs w.lo (hint%131072) && derives xs w.hi.neg (hint/131072)
theorem enclose_sound (hr : r*r=2) (hp : 0≤r) {xs : List Atom} {hint : Nat} {w : Span}
    (x : enclose xs w hint = true) (ok : Realizes r s xs) : w.accepts r s := by
  simp only [enclose,Bool.and_eq_true] at x
  obtain ⟨a,b⟩ := x
  refine ⟨derives_sound hr hp a ok,?_⟩
  have h := derives_sound hr hp b ok
  rw [eval_opposite] at h
  grind

end Disk
