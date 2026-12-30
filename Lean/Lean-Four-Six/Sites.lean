import Rotation
open Std Lean.Grind
namespace Four
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]


def qDot (X Y : Pt) : Q :=
  let term (x y : Q) := Q.mk (x.a*y.a+2*x.b*y.b) (x.a*y.b+x.b*y.a)
  plus (term X.x Y.x) (term X.y Y.y)
def castSite (r : R) (P : Pt) : Site R := ⟨value r P.x,value r P.y⟩
def delta (X Y : Pt) := sub X Y
def oct (v : Pt) (i : Nat) : Q := qDot (force ⟨1,0⟩ i) v
def faces (v : Pt) (L : Q) (i : Nat) : Bool := nonneg (minus L (oct v i))
def sound (A B : Pt) (L : Q) : Bool := (List.range 8).all (faces (delta A B) L)
def hits (A B : Pt) (L : Q) : Bool :=
  (List.range 8).any (fun i => nonneg (minus (oct (delta A B) i) L))
def exactEdge (A B : Pt) (L : Q) : Bool := sound A B L && hits A B L

theorem qDot_value (r : R) (hr : r*r=2) (f A : Pt) :
    value r (qDot f A) = pay r f (value r A.x) (value r A.y) := by
  simp only [qDot, plus, value, pay]
  grind

theorem delta_value (r : R) (hr : r*r=2) (f A B : Pt) :
    value r (qDot f (sub A B)) = Work r f (castSite r A) (castSite r B) := by
  rw [qDot_value r hr]
  simp only [sub, sub_value, Work, castSite]

theorem oct_eq (r : R) (hr : r*r=2) (A B : Pt) (i : Nat) :
    value r (oct (delta A B) i) = Dir r (castSite r A) (castSite r B) i := by
  rw [oct, delta, delta_value r hr, Work, force_value r hr]
  have u : value r ⟨1,0⟩ = 1 := by simp only [value]; grind
  rw [u]
  unfold Dir
  grind
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]


theorem sound_arm (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (A B : Pt) (L : Q) (h : sound A B L = true) :
    Arm r (castSite r A) (castSite r B) (value r L) := by
  intro i
  have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have v := sign_correct r hr hp _ hi
  rw [sub_value, oct_eq r hr] at v
  change Dir r _ _ i.val ≤ _
  grind

theorem hits_lower (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (A B : Pt) (L : Q) (h : hits A B L = true) :
    ∃ i : Fin 8, value r L ≤ Dir r (castSite r A) (castSite r B) i.val := by
  obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp h
  have v := sign_correct r hr hp _ ok
  rw [sub_value, oct_eq r hr] at v
  refine ⟨⟨j,List.mem_range.mp hj⟩,?_⟩
  change value r L ≤ Dir r _ _ j
  grind

theorem exact_distance (r : R) (hr : r*r=2) (hp : 0 ≤ r)
    (A B : Pt) (L : Q) (h : exactEdge A B L = true) :
    Distance r (castSite r A) (castSite r B) (value r L) := by
  rw [exactEdge, Bool.and_eq_true] at h
  have ha := sound_arm r hr hp A B L h.1
  obtain ⟨i,hi⟩ := hits_lower r hr hp A B L h.2
  have h' := ha i
  change Dir r _ _ i.val ≤ value r L at h'
  exact ⟨ha,i, by change Dir r _ _ i.val = value r L; grind⟩


def allPerm (p : List Nat → Bool) (xs : List Nat) : Nat → Bool
  | 0 => p []
  | n+1 => xs.all (fun a => allPerm (fun u => p (a :: u)) (xs.erase a) n)

theorem perm_sound (p : List Nat → Bool) (xs : List Nat) (n : Nat)
    (ok : allPerm p xs n = true) (ys : List Nat)
    (h : ys.Perm xs) (hn : ys.length = n) : p ys = true := by
  induction n generalizing p xs ys with
  | zero =>
    have hy := List.eq_nil_of_length_eq_zero hn
    rw [hy]
    exact ok
  | succ n ih =>
    match ys with
    | [] => simp at hn
    | a::as =>
      have ha : a ∈ xs := h.mem_iff.mp (by simp)
      have hv := h.erase a
      simp at hv
      rw [allPerm] at ok
      exact ih (fun u => p (a::u)) (xs.erase a)
        (List.all_eq_true.mp ok a ha) as hv (by simpa using hn)

end Four
