import Warrant
open Std Lean.Grind
set_option autoImplicit false
namespace Disk
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

/-- Frame indices 0 to 3 are the endpoint runs, 4 to 7 the positive runs. -/
structure Site where
  x : F
  y : F
  deriving DecidableEq, Repr
def Site.plus (p v : Site) : Site := ⟨p.x.add v.x,p.y.add v.y⟩
def Site.minus (p v : Site) : Site := ⟨p.x.sub v.x,p.y.sub v.y⟩
def Site.rev (p : Site) : Site := ⟨p.x.neg,p.y.neg⟩
def Site.byInt (p : Site) (k : Int) : Site := ⟨p.x.times k,p.y.times k⟩
def ptZero : Site := ⟨zero,zero⟩
structure Idx where
  a : Int
  b : Int
  deriving DecidableEq, Repr
def Idx.add (i j : Idx) : Idx := ⟨i.a+j.a,i.b+j.b⟩
def Idx.sub (i j : Idx) : Idx := ⟨i.a-j.a,i.b-j.b⟩
def side : Nat → Idx
  | 0 => ⟨1,0⟩
  | 1 => ⟨0,1⟩
  | 2 => ⟨-1,1⟩
  | 3 => ⟨-1,0⟩
  | 4 => ⟨0,-1⟩
  | _ => ⟨1,-1⟩
def halfR (f : F) : F := form f.a.b (f.a.a/2) f.b.b (f.b.a/2)
def cw (p : Site) : Site := ⟨halfR (p.x.add p.y),halfR (p.y.sub p.x)⟩
def spin : Nat → Site → Site
  | 0,p => p
  | j+1,p => cw (spin j p)
def first (k : Nat) := spin (k%4) ⟨form 40 0 (-30) 20, form 0 0 (-10) 10⟩
def next (k : Nat) := spin (k%4) ⟨form 20 0 (-20) 10,form 60 (-20) (-40) 30⟩
def point (k : Nat) (j : Idx) := ((first k).byInt j.a).plus ((next k).byInt j.b)
def diag (p : Site) (i : Nat) : F :=
  match i with
  | 0 => p.y.neg
  | 1 => p.x.add p.y
  | _ => p.x.neg
def project (a : F) (h : Nat) : Site :=
  match h with
  | 0 => ⟨a,zero⟩
  | 1 => ⟨a.neg,a⟩
  | _ => ⟨zero,a.neg⟩
def cost (x : F) (i : Nat) : F := if i==1 then x.tw else x

/-- Data without a record of the two children. The first leaf is at zero. -/
structure Rim where
  stop : Idx
  dirs : List Nat
  sides : List Nat
  turns : List Nat
  enter : Nat
  leave : Nat
  deriving DecidableEq, Repr

inductive Spec where
  | tip (i : Nat)
  | merge (e : Nat) (a b : Spec)
  deriving Repr, DecidableEq
structure Branch where
  col : Nat
  top : Site
  credit : F
  rim : Rim
  spec : Spec
  deriving DecidableEq, Repr

structure Box where
  br : Branch
  sh : Span
  ft : Span
  deriving DecidableEq, Repr

def single (i : Nat) : Branch :=
  ⟨i,ptZero,cap,⟨⟨0,0⟩,[3*i],[],[],0,0⟩,.tip i⟩
def seedCell (k i : Nat) : Box :=
  ⟨single i,⟨arg,if k<4 then arg else last⟩,⟨form (-3) 2 1 0,form 1 (-1) 1 0⟩⟩

def between (i j : Nat) := 4 - (3*j+8-3*i)%8
def mix (x y : Rim) (h i j e : Nat) (v : Idx) : Rim :=
  ⟨v.sub y.stop, (x.dirs++y.dirs).map (fun d => (d+4)%8),
    x.sides.map (fun d => (d+3)%6) ++ e :: y.sides.map (fun d => (d+3)%6),
    x.turns ++ (x.leave + between i j + y.enter) :: y.turns,
    x.enter + between h i, y.leave + between j h⟩

structure Fork where
  out : Branch
  x : F
  y : F
  ux : F
  vy : F
  deriving Repr
def fork (k : Nat) (L R : Branch) (e : Nat) : Fork :=
  let i := L.col
  let j := R.col
  let h := (j+1)%3
  let v := (side e).sub L.rim.stop
  let d := (R.top.minus L.top).minus (point k v)
  let a := diag d j
  let b := diag d i
  let x := cost a i
  let y := cost b j
  let u := L.credit.sub x
  let w := R.credit.sub y
  ⟨⟨h,L.top.rev.minus (project a i),u.add w,mix L.rim R.rim h i j e v,.merge e L.spec R.spec⟩,x,y,u,w⟩

def Fork.tests (B : Fork) : List Atom :=
  [strong B.x,strong B.y,weak B.ux,weak B.vy,
   strong B.out.credit, weak (cap.sub B.out.credit)]
def sPhase (k : Nat) : List Atom := if k<4 then [] else [strong arg]
def prevSh (k : Nat) (L R : Box) := L.sh.rows ++ R.sh.rows ++ sPhase k
def prevFt (L R : Box) := L.ft.rows ++ R.ft.rows
def shTest (k : Nat) (L R : Box) (e : Nat) :=
  prevSh k L R ++ (fork k L.br R.br e).tests
def fits (r s t : R) (b : Box) : Prop := b.sh.accepts r s ∧ b.ft.accepts r t
def validPair (i j : Nat) : Bool := j==(i+1)%3

/-- This check discharges an entire pair when the children's intervals conflict.
   Otherwise its six extensions use one contradiction witness each. -/
def deadPair (k : Nat) (L R : Box) (hint : Nat) : Bool :=
  if hint<65536 then exclude (prevSh k L R) hint else exclude (prevFt L R) (hint-65536)
def deadShift (k : Nat) (L R : Box) (e hint : Nat) : Bool :=
  exclude (shTest k L R e) hint
def deadAll (k : Nat) (L R : Box) (hint : Nat) : Bool :=
  if hint < 131072 then deadPair k L R hint
  else
    let w := hint-131072
    deadShift k L R 0 (w%65536) &&
    deadShift k L R 1 (w/65536%65536) &&
    deadShift k L R 2 (w/65536^2%65536) &&
    deadShift k L R 3 (w/65536^3%65536) &&
    deadShift k L R 4 (w/65536^4%65536) &&
    deadShift k L R 5 (w/65536^5)

end Disk
