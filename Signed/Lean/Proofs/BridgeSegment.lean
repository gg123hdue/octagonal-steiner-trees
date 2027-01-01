import BridgeWindow
import BridgeHalf
/- Restrictions of a single global cyclic block at every geometric joint.
No choice of a second pressure or angle lift is made in a subbranch. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

variable {k : Nat} {G : Geometry r t k} {pos : Bool} {i : Nat}
variable {α β : Type}
theorem run_length (f : Nat → α) (i n : Nat) : (run f i n).length=n := by
  simp [run]
theorem run_split (f : Nat → α) (i m n : Nat) :
    run f i (m+n) = run f i m ++ run f (i+m) n := by
  have e := List.range'_append (s:=i) (m:=m) (n:=n) (step:=1)
  rw [run,run,run,←e,List.map_append,Nat.one_mul]
theorem run_map (f : Nat → α) (g : α → β) (i n : Nat) :
    (run f i n).map g=run (fun j => g (f j)) i n := by
  simp only [run,List.map_map];rfl
theorem run_congr {f g : Nat → α} {i n : Nat}
    (h : ∀ j, i≤j → j<i+n → f j=g j) : run f i n=run g i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [run_next,run_next,h i (by omega) (by omega),ih (by intro j lo hi;apply h j <;>omega)]

theorem split_run {f : Nat → α} {m n : Nat} {xs ys : List α}
    (h : xs++ys=run f i (m+n)) (l : xs.length=m) :
    xs=run f i m ∧ ys=run f (i+m) n := by
  rw [run_split] at h
  exact List.append_inj h (by rw [l,run_length])

theorem split_gap {f : Nat → α} {m n : Nat} {xs ys : List α} {c : α}
    (h : xs++c::ys=run f i (m+n-1)) (l : xs.length=m-1)
    (a : 0<m) (b : 0<n) :
    xs=run f i (m-1) ∧ c=f (i+m-1) ∧ ys=run f (i+m) (n-1) := by
  rw [show m+n-1=m-1+n by omega] at h
  obtain ⟨x,y⟩ := split_run h l
  rw [show n=(n-1)+1 by omega,run_next] at y
  obtain ⟨u,v⟩ := List.cons.inj y
  rw [show i+(m-1)=i+m-1 by omega] at u
  rw [show i+(m-1)+1=i+m by omega] at v
  exact ⟨x,u,v⟩

theorem Tree.turns_length (x : Tree R) : x.turns.length=x.count-1 := by
  induction x with
  | mark => rfl
  | joint _ _ _ _ l u il iu =>
    rw [Tree.turns,List.length_append,List.length_cons,il,iu,Tree.count_join]
    have a := l.count_pos
    have b := u.count_pos
    omega

def spanSteps (g : Nat → Idx) (p : Bool) (i : Nat) :=
  stepCode (delta p (g i) (g (i+1)))

theorem Tree.travel {x : Tree R} {g : Nat → Idx}
    (h : x.labels=run g i x.count) (pos : Bool) :
    x.start=g i ∧ x.finish=g (i+x.count-1) ∧ x.steps pos=run (spanSteps g pos) i (x.count-1) := by
  induction x generalizing i with
  | mark c v =>
    change [v]=[g i] at h
    have e := (List.cons.inj h).1
    change v=g i ∧ v=g (i+1-1) ∧ []=[]
    exact ⟨e,by rw [e,Nat.add_sub_cancel],rfl⟩
  | joint h' z a b l u il iu =>
    rw [Tree.labels,Tree.count_join] at h
    obtain ⟨el,eu⟩ := split_run h rfl
    obtain ⟨s,d,ls⟩ := il el
    obtain ⟨v,w,bs⟩ := iu eu
    have lp := l.count_pos
    have up := u.count_pos
    rw [Tree.start,Tree.finish,Tree.count_join,Tree.steps,s,d,v,w,ls,bs]
    refine ⟨rfl,by rw [Nat.add_assoc],?_⟩
    rw [show l.count+u.count-1=l.count-1+(u.count-1+1) by omega,
      run_split,run_next (spanSteps g pos) (i+(l.count-1)),
      show i+(l.count-1)=i+l.count-1 by omega,
      show i+l.count-1+1=i+l.count by omega]
    unfold spanSteps
    rw [show i+l.count-1+1=i+l.count by omega]

structure Segment (G : Geometry r t k) (pos : Bool) (x : Tree R) (i : Nat) : Prop where
  low : 1≤i
  high : i+x.count≤G.M.m+1
  proper : x.count<G.M.m
  vertices : x.labels=run G.M.label i x.count
  directions : x.heads pos=run G.dir i x.count
  angles : x.turns=run G.angle i (x.count-1)

namespace Segment
variable {x l u : Tree R} {h : Nat} {z : Pt R} {a b : R}

theorem divide (e : Segment G pos (.joint h z a b l u) i) :
    Segment G (!pos) l i ∧ Segment G (!pos) u (i+l.count) := by
  obtain ⟨lo,hi,ok,lc,dc,tc⟩ := e
  rw [Tree.count_join] at hi ok lc dc tc
  rw [Tree.labels] at lc
  rw [Tree.heads] at dc
  rw [Tree.turns] at tc
  have hL := l.count_pos
  have hU := u.count_pos
  obtain ⟨ll,lu⟩ := split_run lc rfl
  obtain ⟨dl,du⟩ := split_run dc (l.heads_count _)
  obtain ⟨tl,_,tu⟩ := split_gap tc l.turns_length hL hU
  exact ⟨⟨lo,by omega,by omega,ll,dl,tl⟩,⟨by omega,by omega,by omega,lu,du,tu⟩⟩

theorem forces {f : Frame r s k} (e : Segment G pos x i)
    (hr : r*r=2) (p : x.Pure f pos) : HasForces r t k (x.itinerary pos) := by
  have walk := (Tree.travel e.vertices pos).2.2
  obtain ⟨lo,hi,ok,_,dirs,angles⟩ := e
  have hp := x.count_pos
  have hlen : x.count-1+1=x.count := by omega
  have bound : i+(x.count-1)≤G.M.m := by omega
  have proper : 1<i ∨ i+(x.count-1)<G.M.m := by omega
  cases pos with
  | true =>
    let W : Window G := ⟨i,i+(x.count-1),lo,bound,proper⟩
    apply W.forces hr (n:=x.count-1) rfl
    · rw [hlen]; exact dirs
    · exact walk
    · exact angles
  | false =>
    let W : Window G.half := ⟨i,i+(x.count-1),lo,bound,proper⟩
    apply W.forces hr (n:=x.count-1) rfl
    · have hd := Tree.heads_reversed p false
      rw [dirs,run_map] at hd
      rw [hlen];exact hd
    · change x.steps false=run G.half.edge i (x.count-1)
      rw [walk]
      apply run_congr
      intro j _ _
      exact (G.M.halfCode j (j+1)).symm
    · change x.turns=run G.half.angle i (x.count-1)
      rw [angles]
      apply run_congr
      intro j a b
      exact (G.halfAngle (by omega) (by omega)).symm
end Segment

end Oct.Bridge
