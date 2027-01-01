import BridgeGeometry
/- Proper blocks of the global cyclic boundary. Both end counts may be
unknown. The complete stars still record the outside pressure at them. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

variable {k : Nat} {G : Geometry r t k}
structure Window (G : Geometry r t k) where
  first : Nat
  last : Nat
  low : 1≤first
  high : last≤G.M.m
  proper : 1<first ∨ last<G.M.m

namespace Window
variable (W : Window G)

def table : Mesh r := G.M.limit W.first W.last W.high
theorem full (i : Nat) (xs : List Nat) :
    W.table.sum k i xs = G.M.sum k i xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [Mesh.sum,Mesh.sum,ih];rfl

theorem live {i : Nat} (lo : W.first≤i) (hi : i≤W.last) :
    Active W.table (G.initial i) := by
  have p := W.low
  have q := W.high
  have h := W.proper
  refine ⟨Nat.le_trans p lo,lo,hi,?_,?_,[],[],?_⟩
  · change prevAt G.M.m i < i ∨ W.last < prevAt G.M.m i
    unfold prevAt;split <;> omega
  · change i < nextAt G.M.m i ∨ nextAt G.M.m i < W.first
    unfold nextAt;split <;> omega
  · rw [List.nil_append,List.append_nil]
    exact G.shape i (by omega) (by omega)

theorem ready {i n j : Nat} (lo : W.first≤i) (hi : i≤W.last)
    (out : i<W.last → j=G.edge i)
    (rank : W.first<i → i<W.last → n=(G.middle i).length+1) :
    Aligned W.table t k (G.initial i) ⟨n,j,firstLoad (G.dir i),zero,0⟩ := by
  have h := W.live lo hi
  have end' := W.high
  have next (u : i<W.last) : nextAt G.M.m i=i+1 :=
    (G.follows (i:=i) h.lower (by omega)).out
  refine ⟨h,?_,rank,?_,?_,?_⟩
  · change ev r t (firstLoad (G.dir i))=W.table.sum k i (G.initial i).rays
    have q : G.M.star i=(G.initial i).rays := G.shape i h.lower (by omega)
    rw [W.full,←q,eval_load,G.balance i h.lower (by omega)]
  · intro u
    change j=G.M.code i (nextAt G.M.m i)
    rw [next u]
    exact out u
  · intro u
    change 0+1=nextAt G.M.m i-i
    rw [next u];omega
  · intro u
    change eval r t zero + G.M.w i (nextAt G.M.m i) ≤
      pairs G.M.w (interval i (nextAt G.M.m i))
    rw [next u,show interval i (i+1) = [i,i+1] by
      rw [interval,show i+1-i+1=2 by omega];rfl]
    have zz : eval r t zero=0 := congrArg Pt.x (ev_zero r t)
    simp only [pairs,column,zz];grind
end Window

namespace Window
variable (W : Window G)

theorem marks (n : Nat) {i carry : Nat}
    (lo : W.first≤i) (len : i+n=W.last) (front : W.first<i → carry=G.back i) :
    ∃ x : Corner, ∃ xs : List Entry,
    x::xs.map Entry.register ∈ readings k (run G.dir i (n+1)) (run G.edge i n)
      (run G.angle i n) carry ∧
    Chain W.table t k (xs.reverse++[⟨G.initial i,x⟩]) := by
  have p := W.low
  have q := W.high
  induction n generalizing i carry with
  | zero =>
    refine ⟨⟨0,0,firstLoad (G.dir i),zero,0⟩,[],?_,?_⟩
    · simp [run_next,readings]
    · exact ⟨W.ready lo (by omega) (by intro;omega) (by intro;intro;omega),True.intro,True.intro⟩
  | succ n ih =>
    have g := G.gap (i:=i) (by omega) (by omega)
    obtain ⟨x,xs,hx,live⟩ := ih (i:=i+1) (carry:=G.back (i+1))
      (by omega) (by omega) (by intro; rfl)
    let d := spikes k (sect k (G.edge i)) (carry+G.front i+1)
    let c : Corner := ⟨d,G.edge i,firstLoad (G.dir i),zero,0⟩
    let v : Entry := ⟨G.initial (i+1),x⟩
    refine ⟨c,v::xs,?_,?_⟩
    · rw [run_next,run_next G.dir (i+1),run_next G.edge,run_next G.angle]
      rw [run_next] at hx
      exact gap_read g carry hx
    · have ranked (z : W.first<i) (_ : i<W.last) : d=(G.middle i).length+1 := by
        have up : nextAt G.M.m i=i+1 := (G.follows (by omega) (by omega)).out
        have dep := G.inside i (by omega) (by omega)
        rw [up] at dep
        have eq : carry+G.front i+1=sweep (G.edge i) ((G.middle i).length+1) := by
          rw [front z,Geometry.back,Geometry.fan,up,Geometry.edge]
          omega
        dsimp only [d]
        rw [eq,Geometry.edge,spikes_sweep _ _ _ (G.M.range _ _)]
      have ok : Aligned W.table t k (G.initial i) c := W.ready lo (by omega) (by intro;rfl) ranked
      have valid : Chain W.table t k [v] := Chain.tail xs.reverse live
      have add : Chain W.table t k [v,⟨G.initial i,c⟩] :=
        ⟨valid.1,G.follows (by omega) (by omega),ok,True.intro,True.intro⟩
      rw [List.reverse_cons,List.append_assoc]
      exact Chain.splice xs.reverse live add rfl rfl

theorem forces (hr : r*r=2) {B : Rim} {n : Nat}
    (len : W.first+n=W.last)
    (dirs : B.dirs=run G.dir W.first (n+1))
    (sides : B.sides=run G.edge W.first n)
    (turns : B.turns=run G.angle W.first n) : HasForces r t k B := by
  by_cases z : k<4
  · exact ⟨[],by simp [demandTests,z],realizes_nil r t⟩
  obtain ⟨x,xs,h,live⟩ := W.marks n (i:=W.first) (carry:=0) (by omega) len (by intro;omega)
  have ok : Tracks W.table t k (x::xs.map Entry.register).reverse := by
    exact ⟨_,by simp [List.map_reverse],live⟩
  refine ⟨_,?_,ok.passes hr B.dirs.length⟩
  rw [demandTests,ite_eq_right z]
  apply List.mem_map.mpr
  exact ⟨_,by rw [dirs,sides,turns];exact h,rfl⟩
end Window

end Oct.Bridge
