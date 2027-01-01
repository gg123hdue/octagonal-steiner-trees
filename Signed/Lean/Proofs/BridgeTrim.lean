import BridgeSpokes
/- A legal active vertex keeps a contiguous interval of its immutable
star. The two outside labels are retained as sentinels at the ends. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

structure Slice where
  i : Nat
  lo : Nat
  hi : Nat
  mid : List Nat

def Slice.rays (a : Slice) := a.hi::(a.mid++[a.lo])
def Slice.right (a : Slice) (j : Nat) (u : List Nat) : Slice :=
  ⟨a.i,a.lo,j,u⟩
def Slice.left (a : Slice) (j : Nat) (u : List Nat) : Slice :=
  ⟨a.i,j,a.hi,u⟩

structure Active (M : Mesh r) (a : Slice) : Prop where
  lower : 1≤a.i
  floor : M.base≤a.i
  upper : a.i≤M.m
  prev : a.lo<a.i ∨ M.m<a.lo
  next : a.i<a.hi ∨ a.hi<M.base
  kept : ∃ p q, M.star a.i=p++a.rays++q

structure Joined (a b : Slice) : Prop where
  out : a.hi=b.i
  back : b.lo=a.i

variable {M : Mesh r} {a b c : Slice}

theorem Joined.lt (k : Joined a b) (h : Active M a) (q : Active M b) :
    a.i<b.i := by
  have n := h.next
  rw [k.out] at n
  have e := q.floor
  omega

theorem Active.fwd (h : Active M a) : a.hi ∈ M.star a.i := by
  obtain ⟨p,q,z⟩ := h.kept
  rw [z];simp [Slice.rays]
theorem Active.rev (h : Active M a) : a.lo ∈ M.star a.i := by
  obtain ⟨p,q,z⟩ := h.kept
  rw [z];simp [Slice.rays]
theorem Active.sector (h : Active M a) {j l : Nat} (g : successive a.rays j l) :
    successive (M.star a.i) j l := by
  obtain ⟨p,q,z⟩ := h.kept
  obtain ⟨u,v,w⟩ := g
  refine ⟨p++u,v++q,?_⟩
  rw [z,w];simp

theorem Active.right (h : Active M a) {j : Nat} {l : List Nat}
    (step : a.i<j) (g : a.mid=j::l) :
    Active M (a.right j l) := by
  refine ⟨h.lower,h.floor,h.upper,h.prev,.inl step,?_⟩
  obtain ⟨p,q,z⟩ := h.kept
  exact ⟨p++[a.hi],q,by simp [Slice.right,Slice.rays,g,z]⟩
theorem Active.left (h : Active M c) {i : Nat} {u : List Nat}
    (step : i<c.i) (g : c.mid=u++[i]) :
    Active M (c.left i u) := by
  refine ⟨h.lower,h.floor,h.upper,.inl step,h.next,?_⟩
  obtain ⟨p,q,z⟩ := h.kept
  exact ⟨p,c.lo::q,by simp [Slice.left,Slice.rays,g,z]⟩

theorem before (xs : List Nat) : xs=[] ∨ ∃ u x, xs=u++[x] := by
  induction xs with
  | nil => exact .inl rfl
  | cons j xs ih =>
    rcases ih with rfl|⟨u,x,q⟩
    · exact .inr ⟨[],j,rfl⟩
    · exact .inr ⟨j::u,x,by rw [q];rfl⟩

theorem trim (ha : Active M a) (hb : Active M b) (hc : Active M c)
    (ab : Joined a b) (bc : Joined b c) (ear : b.mid=[]) :
    ∃ l u, a.mid=c.i::l ∧ c.mid=u++[a.i] ∧
      M.code a.i c.i=(M.code a.i b.i+1)%6 ∧
      M.code b.i c.i=(M.code a.i b.i+2)%6 := by
  have h : a.i<b.i := ab.lt ha hb
  have q : b.i<c.i := bc.lt hb hc
  have eq : b.rays=[c.i,a.i] := by simp [Slice.rays,ear,ab.back,bc.out]
  have sector : successive (M.star b.i) c.i a.i := hb.sector ⟨[],[],eq⟩
  have fwd : ∃ l, a.mid=c.i::l := by
    cases he : a.mid with
    | nil =>
      have d : successive (M.star a.i) b.i a.lo :=
        ha.sector ⟨[],[],by simp [Slice.rays,he,ab.out]⟩
      have e := M.third a.i b.i _ _ h d sector
      have lo := ha.prev
      have cap := hc.upper
      omega
    | cons v l =>
      have d : successive (M.star a.i) b.i v :=
        ha.sector ⟨[],l++[a.lo],by simp [Slice.rays,he,ab.out]⟩
      have e := M.third a.i b.i _ _ h d sector
      exact ⟨l,by rw [e]⟩
  have back : ∃ u, c.mid=u++[a.i] := by
    rcases before c.mid with he|⟨u,v,he⟩
    · have d : successive (M.star c.i) c.hi b.i :=
        hc.sector ⟨[],[],by simp [Slice.rays,he,bc.back]⟩
      have e := M.third b.i c.i _ _ q sector d
      have hi := hc.next
      have cap := ha.floor
      omega
    · have d : successive (M.star c.i) v b.i :=
        hc.sector ⟨c.hi::u,[],by simp [Slice.rays,he,bc.back]⟩
      have e := M.third b.i c.i _ _ q sector d
      exact ⟨u,by rw [he,e]⟩
  obtain ⟨l,hl⟩ := fwd
  obtain ⟨u,hu⟩ := back
  have cut : successive (M.star a.i) b.i c.i :=
    ha.sector ⟨[],l++[a.lo],by simp [Slice.rays,hl,ab.out]⟩
  refine ⟨l,u,hl,hu,M.nextRay cut,?_⟩
  have e := M.nextRay sector
  rw [M.reverse (show b.i ∈ M.star a.i by rw [←ab.out]; exact ha.fwd)] at e
  have ee := M.range b.i c.i
  unfold reverseSide at e
  omega

end Oct.Bridge
