import BridgeTurn
import OctLatticeTrace
/-! Oriented paths with named first and last edges, recorded intermediate vertices and a physical bend sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)


variable {M J : Type}
abbrev Rule (M J : Type) := (M ⊕ J) → J → (M ⊕ J) → ℕ → Prop
inductive Road (T : Topology M J) (rule : Rule M J) :
    Node M J → (M ⊕ J) → (M ⊕ J) → Node M J → ℕ → List (Node M J) → Prop
  | one {e : M ⊕ J} {x y : Node M J} (step : Across T e x y) : Road T rule x e e y 0 []
  | cons {e f g : M ⊕ J} {x y : Node M J} {j : J} {m n : ℕ} {l : List (Node M J)}
      (step : Across T e x (joint j)) (turn : rule e j f m)
      (tail : Road T rule (joint j) f g y n l) :
      Road T rule x e g y (m+n) (joint j::l)

def Corners (T : Topology M J) (h : Node M J → ℝ × ℝ) : Rule M J :=
  fun e j f m => ∀ x y, Across T e x (joint j) → Across T f (joint j) y →
    Wind.Gauge.Bend (h (joint j)-h x) (h y-h (joint j)) m
def Joined (T : Topology M J) (rule : Rule M J) (a b : Option M) (n : ℕ) :=
  ∃ e f l, Road T rule (leaf a) e f (leaf b) n l ∧ ((leaf a::l)++[leaf b]).Nodup

inductive Pairs (T : Topology M J) (rule : Rule M J) : List (Option M) → List ℕ → Prop
  | one (a : Option M) : Pairs T rule [a] []
  | cons {a b : Option M} {xs : List (Option M)} {n : ℕ} {ns : List ℕ}
      (path : Joined T rule a b n) (tail : Pairs T rule (b::xs) ns) :
      Pairs T rule (a::b::xs) (n::ns)

variable {T : Topology M J} {rule : Rule M J} {e f g : M ⊕ J} {j : J}
  {x y : Node M J} {m n : ℕ} {l : List (Node M J)}

theorem Road.start (p : Road T rule x e f y n l) : ∃ z, Across T e x z := by
  cases p with
  | one s => exact ⟨_,s⟩
  | cons s _ _ => exact ⟨_,s⟩

theorem Road.finish (p : Road T rule x e f y n l) : ∃ z, Across T f z y := by
  induction p with
  | one s => exact ⟨_,s⟩
  | cons _ _ _ ih => exact ih

end Oct.Bridge.Rooted
