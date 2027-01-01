import BridgeTrim
/- Uniqueness of pressure coordinates in any ordered scalar ring. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

theorem cancel_nonzero {a b d : R} (h : d≠0) (p : a*d=b*d) : a=b := by
  have zz : (a-b)*d=0 := by grind
  have e : a-b=0 ∨ 0<a-b ∨ 0< -(a-b) := by grind
  have f : 0<d ∨ 0< -d := by grind
  rcases e with e|e|e
  · grind
  · rcases f with f|f <;> have g := mul_pos e f <;> grind
  · rcases f with f|f <;> have g := mul_pos e f <;> grind

theorem independent {x y a b : R} {u v : Pt R} (h : u.cross v≠0)
    (p : (u.scale x).plus (v.scale y) = (u.scale a).plus (v.scale b)) :
    x=a ∧ y=b := by
  have evalX (x y : R) : ((u.scale x).plus (v.scale y)).cross v=x*u.cross v := by
    simp only [Pt.cross,Pt.scale,Pt.plus];grind
  have evalY (x y : R) : u.cross ((u.scale x).plus (v.scale y))=y*u.cross v := by
    simp only [Pt.cross,Pt.scale,Pt.plus];grind
  exact ⟨cancel_nonzero h (by rw [←evalX x y,p,evalX]),cancel_nonzero h (by rw [←evalY x y,p,evalY])⟩

theorem solved (hr : r*r=2)
    {u v : Normal} {x y : F} {a b : R} {z : Site}
    (hx : ((u.x.mul v.y).sub (u.y.mul v.x)).apart = true)
    (h : (act x u).plus (act y v) = z)
    (p : ev r t z = ((normVec r u).scale a).plus ((normVec r v).scale b)) :
    eval r t x=a ∧ eval r t y=b := by
  have q := value_ne r hr _ hx
  rw [eval_sub,eval_mul r hr,eval_mul r hr] at q
  have e := congrArg (ev r t) h
  rw [ev_add,ev_act hr,ev_act hr,p] at e
  exact independent (u:=normVec r u) (v:=normVec r v) q e

/-- Data invariant of the numerical checker. Only counts of genuinely
interior marks matter. For the last mark even the outgoing edge is dummy. -/
structure Aligned (M : Mesh r) (t : R) (k : Nat) (a : Slice) (x : Corner) : Prop
    extends Active M a where
  load : ev r t x.mass = M.sum k a.i a.rays
  rank : M.base<a.i → a.i<M.m → x.n=a.mid.length+1
  code : a.i<M.m → x.out=M.code a.i a.hi
  span : a.i<M.m → x.count+1=a.hi-a.i
  spent : a.i<M.m →
    eval r t x.used + M.w a.i a.hi ≤ pairs M.w (interval a.i a.hi)

variable {k : Nat} {M : Mesh r} {a b c : Slice} {x y z : Corner}
def inward (k : Nat) (x : Corner) := heading ((sect k x.out+4)%8)
def outward (k : Nat) (y : Corner) := heading (sect k y.out)

structure Triangle (M : Mesh r) (t : R) (k : Nat)
    (a b c : Slice) (x y z : Corner) : Prop where
  left : Aligned M t k a x
  top : Aligned M t k b y
  right : Aligned M t k c z
  ab : Joined a b
  bc : Joined b c
  ear : y.n<2

namespace Triangle
variable (q : Triangle M t k a b c x y z)
include q
theorem first : a.i<b.i := q.ab.lt q.left.toActive q.top.toActive
theorem second : b.i<c.i := q.bc.lt q.top.toActive q.right.toActive
theorem low : M.base<b.i := Nat.lt_of_le_of_lt q.left.floor q.first
theorem high : b.i<M.m := Nat.lt_of_lt_of_le q.second q.right.upper
theorem high' : a.i<M.m := Nat.lt_trans q.first q.high
theorem one : y.n=1 ∧ b.mid=[] := by
  have he := q.top.rank q.low q.high
  have yy := q.ear
  exact ⟨by omega,List.length_eq_zero_iff.mp (by omega)⟩
theorem codes : x.out=M.code a.i b.i ∧ y.out=M.code b.i c.i := by
  rw [q.left.code q.high',q.top.code q.high,q.ab.out,q.bc.out]
  trivial
theorem cut :
    ∃ l u, a.mid=c.i::l ∧ c.mid=u++[a.i] ∧
      M.code a.i c.i=(x.out+1)%6 ∧ y.out=(x.out+2)%6 := by
  rw [q.codes.1,q.codes.2]
  exact trim q.left.toActive q.top.toActive q.right.toActive q.ab q.bc q.one.2
theorem incoming :
    (normVec r (inward k x)).scale (M.w a.i b.i) = M.pull k b.i a.i := by
  have h : b.i∈M.star a.i := q.ab.out ▸ q.left.toActive.fwd
  simp only [inward,normal_eq,Mesh.pull,M.opposite h k,q.codes.1,M.symm a.i b.i]
theorem outgoing :
    (normVec r (outward k y)).scale (M.w b.i c.i) = M.pull k b.i c.i := by
  simp only [outward,normal_eq,Mesh.pull,q.codes.2]
theorem balance :
    ev r t y.mass =
    ((normVec r (inward k x)).scale (M.w a.i b.i)).plus
    ((normVec r (outward k y)).scale (M.w b.i c.i)) := by
  have eq : b.rays=[c.i,a.i] := by simp [Slice.rays,q.one.2,q.ab.back,q.bc.out]
  rw [q.incoming,q.outgoing,q.top.load,eq]
  apply Pt.eq <;> simp only [Mesh.sum,origin,Pt.plus] <;> grind
end Triangle

def inwardAdd (k : Nat) (x : Corner) (X : F) := act X (inward k x)
def outwardAdd (k : Nat) (y : Corner) (Y : F) := act Y (outward k y)
def xUpdate (k : Nat) (x y : Corner) (X Y : F) : Corner :=
  ⟨x.n-1,(x.out+1)%6,x.mass.plus (inwardAdd k x X),
    (x.used.add X).add (y.used.add Y),x.count+y.count+1⟩
def zUpdate (k : Nat) (y z : Corner) (Y : F) : Corner :=
  {z with n:=z.n-1,mass:=z.mass.plus (outwardAdd k y Y)}
def tests (x y : Corner) (X Y : F) : List Atom :=
  [weak X,weak Y,weak (cap.sub X),weak (cap.sub Y),
    weak ((cap.times (x.count+1:Int)).sub (x.used.add X)),
    weak ((cap.times (y.count+1:Int)).sub (y.used.add Y))]

theorem cropIncome (M : Mesh r) (k i b : Nat) (rs : List Nat) (h : b ∈ M.star i) :
    (M.sum k i (b::rs)).plus (M.pull k b i)=M.sum k i rs := by
  rw [Mesh.sum,M.pull_rev h]
  apply Pt.eq <;> simp only [Pt.plus,Pt.rev] <;> grind
theorem cropOutgoing (M : Mesh r) (k i b : Nat) (rs : List Nat) (h : b ∈ M.star i) :
    (M.sum k i (rs++[b])).plus (M.pull k b i)=M.sum k i rs := by
  rw [Mesh.sum_last,M.pull_rev h]
  apply Pt.eq <;> simp only [Pt.plus,Pt.rev] <;> grind

namespace Triangle
variable (q : Triangle M t k a b c x y z)
include q
variable {X Y : F}

theorem funded (hx : eval r t X = M.w a.i b.i) (hy : eval r t Y = M.w b.i c.i) :
    Realizes r t (tests x y X Y) := by
  have l := M.pressure.edge q.left.lower q.first q.top.upper
  have u := M.pressure.edge q.top.lower q.second q.right.upper
  have L := M.pressure.contiguous q.left.lower q.first q.top.upper
  have U := M.pressure.contiguous q.top.lower q.second q.right.upper
  have left := q.left.spent q.high'
  have right := q.top.spent q.high
  rw [q.ab.out] at left
  rw [q.bc.out] at right
  have c1 := q.left.span q.high'
  have c2 := q.top.span q.high
  rw [q.ab.out] at c1
  rw [q.bc.out] at c2
  rw [←c1] at L
  rw [←c2] at U
  unfold tests
  refine realizes_cons (weak_ok ?_) (realizes_cons (weak_ok ?_) (realizes_cons (weak_ok ?_)
    (realizes_cons (weak_ok ?_) (realizes_cons (weak_ok ?_)
    (realizes_cons (weak_ok ?_) (realizes_nil r t))))))
  · rw [hx];exact M.pressure.positive _ _
  · rw [hy];exact M.pressure.positive _ _
  · rw [eval_diff,eval_unit,hx];grind
  · rw [eval_diff,eval_unit,hy];grind
  · rw [eval_diff,eval_times,eval_unit,eval_add,hx];grind
  · rw [eval_diff,eval_times,eval_unit,eval_add,hy];grind

theorem update (hr : r*r=2) (hx : eval r t X = M.w a.i b.i)
    (hy : eval r t Y = M.w b.i c.i) :
    ∃ l u, Aligned M t k (a.right c.i l) (xUpdate k x y X Y) ∧
           Aligned M t k (c.left a.i u) (zUpdate k y z Y) := by
  obtain ⟨l,u,ha,hc,code,_⟩ := q.cut
  have e := q.first
  have f := q.second
  have ac := Nat.lt_trans e f
  refine ⟨l,u,⟨q.left.toActive.right ac ha,?_,?_,?_,?_,?_⟩,
              ⟨q.right.toActive.left ac hc,?_,?_,?_,?_,?_⟩⟩
  · have sp : a.rays=b.i::(a.right c.i l).rays := by
      simp [Slice.rays,Slice.right,ha,q.ab.out]
    change ev r t (x.mass.plus (inwardAdd k x X))=_
    rw [ev_add,inwardAdd,ev_act hr,hx,q.incoming,q.left.load,sp]
    exact cropIncome M k _ _ _ (q.ab.out ▸ q.left.toActive.fwd)
  · intro lo hi
    simp only [Slice.right,xUpdate,q.left.rank lo hi,ha,List.length_cons]
    omega
  · intro _;exact code.symm
  · intro _
    have l1 := q.left.span q.high'
    have l2 := q.top.span q.high
    rw [q.ab.out] at l1;rw [q.bc.out] at l2
    simp only [xUpdate,Slice.right];omega
  · intro _
    have l1 := q.left.spent q.high'
    have l2 := q.top.spent q.high
    rw [q.ab.out] at l1;rw [q.bc.out] at l2
    have z1 := M.pressure.join e f
    simp only [xUpdate,Slice.right,eval_add,hx,hy]
    grind
  · have sp : c.rays=(c.left a.i u).rays++[b.i] := by
      simp [Slice.rays,Slice.left,hc,q.bc.back]
    change ev r t (z.mass.plus (outwardAdd k y Y))=_
    rw [ev_add,outwardAdd,ev_act hr,hy,q.outgoing,q.right.load,sp]
    exact cropOutgoing M k _ _ _ (q.bc.back ▸ q.right.toActive.rev)
  · intro lo hi
    simp only [Slice.left,zUpdate,q.right.rank lo hi,hc,List.length_append,List.length_cons,List.length_nil]
    omega
  · exact q.right.code
  · exact q.right.span
  · exact q.right.spent
end Triangle

end Oct.Bridge
