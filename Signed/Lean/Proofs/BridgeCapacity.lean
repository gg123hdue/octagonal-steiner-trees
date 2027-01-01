import BridgeTests
/- Only nonnegative weights and the ordinary all-subsets forest cap.
No interval-cut inequalities are required as input. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

def column (w : Nat → Nat → R) (i : Nat) : List Nat → R
  | [] => 0
  | j::js => w i j + column w i js
def across (w : Nat → Nat → R) (ys : List Nat) : List Nat → R
  | [] => 0
  | i::is => column w i ys + across w ys is
def pairs (w : Nat → Nat → R) : List Nat → R
  | [] => 0
  | i::is => column w i is + pairs w is

theorem column_append (w : Nat → Nat → R) (i : Nat) (xs ys : List Nat) :
    column w i (xs++ys)=column w i xs+column w i ys := by
  induction xs with
  | nil => simp only [List.nil_append,column]; grind
  | cons a xs ih => simp only [List.cons_append,column,ih];grind

theorem across_append (w : Nat → Nat → R) (xs ys zs : List Nat) :
    across w (ys++zs) xs=across w ys xs + across w zs xs := by
  induction xs with
  | nil => simp only [across]; grind
  | cons a xs ih => simp only [across,column_append,ih];grind

theorem pairs_append (w : Nat → Nat → R) (xs ys : List Nat) :
    pairs w (xs++ys)=pairs w xs+pairs w ys+across w ys xs := by
  induction xs with
  | nil => simp only [List.nil_append,pairs,across]; grind
  | cons a xs ih => simp only [List.cons_append,pairs,across,column_append,ih];grind

structure Cap (r : R) (m : Nat) (w : Nat → Nat → R) : Prop where
  positive : ∀ a b, 0≤w a b
  forest : ∀ xs : List Nat, xs.Nodup → (∀ v∈xs, 1≤v ∧ v≤m) →
    pairs w xs ≤ (28+4*r)*((xs.length-1 : Nat):R)

variable {m : Nat} {w : Nat → Nat → R}

theorem Cap.col_nonneg (p : Cap r m w) (i : Nat) (xs : List Nat) :
    0≤column w i xs := by
  induction xs with
  | nil => simp [column]
  | cons j xs ih => have e := p.positive i j;rw [column];grind
theorem Cap.across_nonneg (p : Cap r m w) (ys xs : List Nat) :
    0≤across w ys xs := by
  induction xs with
  | nil => simp [across]
  | cons i xs ih => have e := p.col_nonneg i ys;rw [across];grind

theorem Cap.split (p : Cap r m w) (a b c : Nat) (l u : List Nat) :
    pairs w (a::l++[b])+pairs w (b::u++[c])+w a c ≤
      pairs w (a::l++[b]++(u++[c])) := by
  have e := p.across_nonneg (u++[c]) l
  have f := p.col_nonneg a u
  have lo : w a c ≤ across w (u++[c]) (a::l) := by
    rw [across,column_append,column,column];grind
  have eq : pairs w (a::l++[b]++(u++[c])) =
      pairs w (a::l++[b]) + pairs w (b::u++[c]) + across w (u++[c]) (a::l) := by
    rw [List.append_assoc,pairs_append,across_append,pairs_append w (a::l) [b]]
    simp only [List.cons_append,List.nil_append,pairs,column]
    grind
  rw [eq];grind

def interval (a b : Nat) := List.range' a (b-a+1)

theorem range_front {a b : Nat} (h : a<b) :
    interval a b = a::List.range' (a+1) (b-a-1) ++ [b] := by
  rw [interval,List.range'_1_concat,show a+(b-a)=b by omega]
  have hh : b-a=(b-a-1)+1 := by omega
  conv => lhs;arg 1;arg 2;rw [hh]
  rw [List.range'_succ]

theorem range_join {a b c : Nat} (h : a<b) (q : b<c) :
    interval a c = interval a b ++ (List.range' (b+1) (c-b-1) ++ [c]) := by
  have aux : List.range' (b+1) (c-b-1) ++ [c] = List.range' (b+1) (c-b) := by
    conv => rhs;arg 2;rw [show c-b=(c-b-1)+1 by omega]
    rw [List.range'_1_concat,show b+1+(c-b-1)=c by omega]
  rw [aux,interval,interval,show b+1=a+1*(b-a+1) by omega,List.range'_append]
  rw [show b-a+1+(c-b)=c-a+1 by omega]

theorem Cap.join (p : Cap r m w) {a b c : Nat} (h : a<b) (q : b<c) :
    pairs w (interval a b)+pairs w (interval b c)+w a c ≤ pairs w (interval a c) := by
  rw [range_join h q,range_front h,range_front q]
  exact p.split a b c _ _

theorem Cap.edge (p : Cap r m w) {a b : Nat} (h : 1≤a) (q : a<b) (e : b≤m) :
    w a b ≤ 28+4*r := by
  have v := p.forest [a,b] (by simp;omega) (by simp;omega)
  simp only [pairs,column,List.length_cons,List.length_nil] at v
  grind

theorem Cap.contiguous (p : Cap r m w) {a b : Nat} (h : 1≤a) (q : a<b) (e : b≤m) :
    pairs w (interval a b) ≤ (28+4*r)*((b-a:Nat):R) := by
  have v := p.forest (interval a b) (List.nodup_range') (by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hx
    omega)
  simpa only [Oct.Bridge.interval,List.length_range',Nat.add_sub_cancel] using v

end Oct.Bridge
