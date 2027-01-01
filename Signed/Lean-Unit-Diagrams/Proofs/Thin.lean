import Lattice
set_option autoImplicit false
namespace Disk
abbrev Links := List (Box × Box)
def Possible (k : Nat) (x y : Box) :=
  validPair x.br.col y.br.col = true ∧ ∀ hint : Nat, deadAll k x y hint ≠ true
def Thin (k : Nat) (xs ys : List Box) (es : Links) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, Possible k x y → (x,y) ∈ es

def trim (k : Nat) (x : Box) : List Box → List Nat → Links
  | [], _ => []
  | v::vs, h::hs =>
    let z := trim k x vs hs
    if validPair x.br.col v.br.col && !deadAll k x v h then (x,v)::z else z
  | v::vs, [] => (x,v)::trim k x vs []

theorem trim_sound (k : Nat) (x y : Box) (p : Possible k x y)
    (ys : List Box) (h : y ∈ ys) (hint : List Nat) : (x,y) ∈ trim k x ys hint := by
  induction ys generalizing hint with
  | nil => contradiction
  | cons v vs ih =>
    cases hint with
    | nil =>
      rw [trim,List.mem_cons]
      rcases List.mem_cons.mp h with h|h
      · exact Or.inl (by rw [h])
      · exact Or.inr (ih h _)
    | cons i is =>
      rw [trim]
      rcases List.mem_cons.mp h with h|h
      · subst v
        have a := p.1
        have b := p.2 i
        simp [a,b]
      · have r := ih h is
        split
        · exact List.mem_cons_of_mem _ r
        · exact r

def matrix (k : Nat) (ys : List Box) : List Box → List (List Nat) → Links
  | [], _ => []
  | v::vs, h::hs => trim k v ys h ++ matrix k ys vs hs
  | v::vs, [] => trim k v ys [] ++ matrix k ys vs []

theorem matrix_sound (k : Nat) (xs ys : List Box) (hint : List (List Nat)) :
    Thin k xs ys (matrix k ys xs hint) := by
  intro x a y b p
  induction xs generalizing hint with
  | nil => contradiction
  | cons v vs ih =>
    cases hint <;> rw [matrix,List.mem_append] <;>
      rcases List.mem_cons.mp a with a|a
    · subst v
      exact Or.inl (trim_sound k x y p _ b _)
    · exact Or.inr (ih _ a)
    · subst v
      exact Or.inl (trim_sound k x y p _ b _)
    · exact Or.inr (ih _ a)

theorem useMatrix {k : Nat} {xs ys : List Box} {es : Links} (hints : List (List Nat))
    (proof : matrix k ys xs hints = es) : Thin k xs ys es :=
  proof ▸ matrix_sound k xs ys hints

theorem thinUnion {k : Nat} {xs xs' ys : List Box} {es es' : Links}
    (a : Thin k xs ys es) (b : Thin k xs' ys es') :
    Thin k (xs++xs') ys (es++es') := by
  intro x h y v p
  rw [List.mem_append]
  rcases List.mem_append.mp h with h|h
  · exact Or.inl (a x h y v p)
  · exact Or.inr (b x h y v p)

end Disk
