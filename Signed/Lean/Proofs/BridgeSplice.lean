import BridgeRoad
/-! Concatenation through a bend, through one shared edge and between two blocks of consecutive leaf paths. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f g : M ⊕ J} {j : J} {x y z : Node M J} {a b : Option M}
  {u v w : Limb M J} {m n : ℕ} {l : List (Node M J)}

variable {rule : Rule M J} {k : ℕ} {t : M ⊕ J} {r : List (Node M J)}

theorem Across.unique (a : Across T e x y) (b : Across T e z y) : x=z := by
  unfold Across at *
  grind

theorem Road.merge {w' : Node M J} (p : Road T rule x e f y n l)
    (link : Across T f z y) (q : Road T rule z f g w' m r) :
    Road T rule x e g w' (n+m) (l++r) := by
  induction p with
  | one a =>
    have hx := a.unique link
    rw [hx,Nat.zero_add,List.nil_append]
    exact q
  | cons step turn _ ih =>
    rw [Nat.add_assoc,List.cons_append]
    exact .cons step turn (ih link q)

theorem Road.join_aux (p : Road T rule x e f y n l)
    (atj : y = joint j) (turn : rule f j g k)
    (q : Road T rule (joint j) g t z m r) :
    Road T rule x e t z (n+k+m) (l++joint j::r) := by
  induction p with
  | one a =>
    rw [atj] at a
    rw [Nat.zero_add,List.nil_append]
    exact .cons a turn q
  | cons step first _ ih =>
    simpa only [List.cons_append,Nat.add_assoc] using Road.cons step first (ih atj turn)

theorem Road.snoc (p : Road T rule x e f (joint j) n l)
    (turn : rule f j g m) (step : Across T g (joint j) y) :
    Road T rule x e g y (n+m) (l++[joint j]) := by
  simpa using p.join_aux rfl turn (.one step)

theorem Pairs.splice {xs ys u : List (Option M)} {ns ms : List ℕ}
    (p : Pairs T rule xs ns) (q : Pairs T rule (b::ys) ms)
    (last : xs=u++[a]) (atPair : Joined T rule a b n) :
    Pairs T rule (xs++b::ys) (ns++n::ms) := by
  induction p generalizing u with
  | one x =>
    have h := congrArg List.length last
    simp at h
    subst u
    have hx : x=a := List.cons.inj last |>.1
    subst x
    exact .cons atPair q
  | cons path _ ih =>
    cases u with
    | nil => simp at last
    | cons x u =>
      exact .cons path (ih (List.cons.inj last).2)

end Oct.Bridge.Rooted
