import BridgeErase
/- A single global positive triangulation feeds all proper subwords.
The back end of each gap is derived from the lifted fan and its front,
including its exact residue, rather than supplied as an input. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

variable {k : Nat} {M : Mesh r}
def run {α : Type} (f : Nat → α) (i n : Nat) :=
  (List.range' i n).map f
@[simp] theorem run_zero {α : Type} (f : Nat → α) (i : Nat) :
    run f i 0=[] := rfl
theorem run_next {α : Type} (f : Nat → α) (i n : Nat) :
    run f i (n+1) = f i :: run f (i+1) n := by
  rw [run,List.range'_succ,List.map_cons];rfl

def prevAt (m i : Nat) := if i=1 then m else i-1
def nextAt (m i : Nat) := if i=m then 1 else i+1

/-- The only fan information required at a vertex is the lifted compass
ray through that fan. Each star has both cyclic neighbours at its ends. -/
structure Geometry (r t : R) (k : Nat) where
  M : Mesh r
  dir : Nat → Nat
  front : Nat → Nat
  middle : Nat → List Nat
  shape : ∀ i, 1≤i → i≤M.m →
    M.star i=nextAt M.m i::(middle i++[prevAt M.m i])
  directions : ∀ i, 1≤i → i≤M.m → dir i ∈ [0,2,3,4,6,7]
  ray : ∀ i, 1≤i → i≤M.m →
    (front i+sect k (M.code i (nextAt M.m i))+1)%8=dir i
  inside : ∀ i, 1≤i → i≤M.m →
    front i<sweep (M.code i (nextAt M.m i)) ((middle i).length+1)
  balance : ∀ i, 1≤i → i≤M.m →
    M.sum k i (M.star i)=(support r t (dir i)).scale 40

def Mesh.limit (M : Mesh r) (b u : Nat) (hi : u≤M.m) : Mesh r :=
  { M with
    base := b
    m := u
    pressure := ⟨M.pressure.positive,fun xs ok lo => M.pressure.forest xs ok
      (fun i h => ⟨(lo i h).1,Nat.le_trans (lo i h).2 hi⟩)⟩ }

theorem Mesh.fanEnd (M : Mesh r) (k i : Nat) {x y : Nat}
    {mid : List Nat} {p q : List Nat}
    (h : M.star i=p++(x::(mid++[y]))++q) :
    (sect k (M.code i x)+sweep (M.code i x) (mid.length+1))%8 = sect k (M.code i y) := by
  have e := (stepCount k _ (M.range i x)).2
  induction mid generalizing p x with
  | nil =>
    have sect' := M.nextRay (i:=i) (a:=x) (b:=y) ⟨p,q,by simpa using h⟩
    rw [sect',List.length_nil,sweep,sweep,Nat.add_zero,e]
    exact Nat.mod_eq_of_lt (by unfold sect;omega)
  | cons v mid ih =>
    have sect' := M.nextRay (i:=i) (a:=x) (b:=v) ⟨p,(mid++[y])++q,by simpa using h⟩
    have rest : M.star i = (p++[x])++(v::(mid++[y]))++q := by rw [h];simp
    have rec' := ih rest (stepCount k _ (M.range i v)).2
    rw [List.length_cons,sweep,←sect']
    rw [←sect'] at e
    omega

namespace Geometry
variable (G : Geometry r t k)
def initial (i : Nat) : Slice :=
  ⟨i,prevAt G.M.m i,nextAt G.M.m i,G.middle i⟩
def fan (i : Nat) := sweep (G.M.code i (nextAt G.M.m i)) ((G.middle i).length+1)
def back (i : Nat) := G.fan i - G.front i - 1
def angle (i : Nat) := 1+G.front i+G.back (i+1)
def edge (i : Nat) := G.M.code i (i+1)

theorem follows {i : Nat} (lo : 1≤i) (hi : i<G.M.m) :
    Joined (G.initial i) (G.initial (i+1)) := by
  constructor
  · change nextAt G.M.m i=i+1
    simp [nextAt,Nat.ne_of_lt hi]
  · change prevAt G.M.m (i+1)=i
    unfold prevAt;split <;> omega

theorem gap {i : Nat} (lo : 1≤i) (hi : i<G.M.m) :
    Gap k (G.dir i) (G.edge i) (G.dir (i+1)) (G.angle i) (G.front i) (G.back (i+1)) := by
  have first : nextAt G.M.m i=i+1 := (G.follows lo hi).out
  have last : prevAt G.M.m (i+1)=i := (G.follows lo hi).back
  have left := G.ray i lo (by omega)
  rw [first] at left
  have right := G.ray (i+1) (by omega) hi
  have ray : i+1∈G.M.star i := by rw [G.shape i lo (by omega),first]; simp
  have old := G.M.opposite ray k
  have end' := G.M.fanEnd k (i+1) (x:=nextAt G.M.m (i+1)) (y:=prevAt G.M.m (i+1))
    (mid:=G.middle (i+1)) (p:=[]) (q:=[]) (by simp [G.shape (i+1) (by omega) hi])
  rw [last,old] at end'
  have deep := G.inside (i+1) (by omega) hi
  refine ⟨left,?_,by omega,rfl⟩
  unfold back fan edge
  omega
end Geometry

end Oct.Bridge
