import Std
/- Homogeneous comparisons of affine functions over Z[√2]. -/
set_option autoImplicit false
namespace Disk
structure Q where
  a : Int
  b : Int
  deriving BEq, DecidableEq, Repr

def Q.add (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b⟩
def Q.sub (x y : Q) : Q := ⟨x.a-y.a,x.b-y.b⟩
def Q.mul (x y : Q) : Q := ⟨x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a⟩
def Q.neg (x : Q) : Q := ⟨-x.a,-x.b⟩
def Q.tw (x : Q) : Q := ⟨2*x.b,x.a⟩
def Q.times (x : Q) (m : Int) : Q := ⟨x.a*m,x.b*m⟩
def Q.nonneg (x : Q) : Bool :=
  if x.a ≥ 0 then x.b ≥ 0 || x.a*x.a ≥ 2*x.b*x.b
  else x.b ≥ 0 && 2*x.b*x.b ≥ x.a*x.a
def Q.pos (x : Q) : Bool := !x.neg.nonneg
def Q.nz (x : Q) : Bool := x.a != 0 || x.b != 0

structure F where
  a : Q
  b : Q
  deriving BEq, DecidableEq, Repr

def form (a b c d : Int) : F := ⟨⟨a,b⟩,⟨c,d⟩⟩
def F.add (x y : F) : F := ⟨x.a.add y.a,x.b.add y.b⟩
def F.sub (x y : F) : F := ⟨x.a.sub y.a,x.b.sub y.b⟩
def F.mul (x : F) (v : Q) : F := ⟨x.a.mul v,x.b.mul v⟩
def F.times (x : F) (m : Int) : F := ⟨x.a.times m,x.b.times m⟩
def F.neg (x : F) : F := ⟨x.a.neg,x.b.neg⟩
def F.tw (x : F) : F := ⟨x.a.tw,x.b.tw⟩
def F.ev (f x : F) : Q := (f.a.mul x.b).sub (f.b.mul x.a)
def F.ok (f x : F) : Bool := (f.ev x).nonneg
def F.above (f x : F) : Bool := (f.ev x).pos

def zero := form 0 0 0 0
def arg := form 0 0 1 0
def one := form 1 0 0 0
def last := form (-1) 0 1 0
def cap := form 28 4 0 0

structure Span where
  lo : F
  hi : F
  deriving BEq, DecidableEq, Repr

def Span.valid (w : Span) : Bool :=
  w.lo.b.pos && w.hi.b.pos && w.lo.ok w.hi
def Span.common (w v : Span) : Bool := w.lo.ok v.hi && v.lo.ok w.hi
def Span.meet (w v : Span) : Span :=
  ⟨if w.lo.above v.lo then v.lo else w.lo, if w.hi.ok v.hi then w.hi else v.hi⟩
def Span.hull (w v : Span) : Span :=
  ⟨if w.lo.above v.lo then w.lo else v.lo, if w.hi.ok v.hi then v.hi else w.hi⟩
def Span.positive (w : Span) (f : F) : Bool := f.above w.lo || f.above w.hi
def Span.live (w : Span) (f : F) : Bool := f.ok w.lo || f.ok w.hi
def Span.cut (w : Span) (f : F) : Option Span :=
  if f.b.nz then
    if f.b.nonneg then
      if f.ok w.lo then some w else if f.ok w.hi then some ⟨f,w.hi⟩ else none
    else
      if f.ok w.hi then some w else if f.ok w.lo then some ⟨w.lo,f.neg⟩ else none
  else if f.a.nonneg then some w else none
def Span.clip : Span → List F → Option Span
  | w, [] => some w
  | w, f::t => match w.cut f with
    | none => none
    | some v => Span.clip v t
def Span.filter (w : Span) (weak strong : List F) : Option Span :=
  match w.clip (weak ++ strong) with
  | none => none
  | some v => if strong.all (v.positive ·) then some v else none
end Disk
