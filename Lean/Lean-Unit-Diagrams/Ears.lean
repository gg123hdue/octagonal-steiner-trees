import Thin
/- Directed boundary words and the linear inequalities of ear elimination.
   All demands and edge weights are scaled by 40. -/
set_option autoImplicit false
namespace Disk
def sect (k j : Nat) : Nat := (j + (if j<3 then 0 else 1) + 8 - k%4) % 8
def normals (k : Nat) (v : Nat) : Bool :=
  let j := (v+k%4)%8
  j != 3 && j != 7
def spikes (k g : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => spikes k g n + if normals k (g+n+1) then 1 else 0
def firstLoad (d : Nat) : Site :=
  let a : Site := ⟨form 40 0 0 0,form 0 0 40 0⟩
  let b : Site := ⟨form (-80) 40 40 0,form (-40) 0 0 0⟩
  let c := (a.plus b).rev
  match d with
  | 0 => a
  | 3 => c
  | 6 => b
  | 4 => a.rev
  | 7 => c.rev
  | _ => b.rev

structure Corner where
  n : Nat
  out : Nat
  mass : Site
  used : F
  count : Nat
  deriving Repr

/-- The two ends are never eliminated. The first count can be arbitrary. -/
def readings (k : Nat) : List Nat → List Nat → List Nat → Nat → List (List Corner)
  | [],_,_,_ => []
  | [d],_,_,_ => [[⟨0,0,firstLoad d,zero,0⟩]]
  | d::b::ds, j::zs, u::ts, carry =>
    let g := sect k j
    let l := (d+7-g)%8
    let r := (g+12-b)%8
    let used := l+r+1
    if u<used || (u-used)%8 != 0 then []
    else
      let p := (u-used)/8
      (List.range (p+1)).flatMap fun a =>
        let m := spikes k g (carry+l+1) + 6*a
        (readings k (b::ds) zs ts (r+8*(p-a))).map fun rest =>
          ⟨m,j,firstLoad d,zero,0⟩::rest
  | _,_,_,_ => []

structure Normal where
  x : Q
  y : Q
def heading (d : Nat) : Normal :=
  let u : Q := ⟨1,0⟩
  let q : Q := ⟨-1,1⟩
  match d with
  | 0 => ⟨u,q⟩
  | 1 => ⟨q,u⟩
  | 2 => ⟨q.neg,u⟩
  | 3 => ⟨u.neg,q⟩
  | 4 => ⟨u.neg,q.neg⟩
  | 5 => ⟨q.neg,u.neg⟩
  | 6 => ⟨q,u.neg⟩
  | _ => ⟨u,q.neg⟩
def cross (p : Site) (u : Normal) : F := (p.x.mul u.y).sub (p.y.mul u.x)
def act (x : F) (u : Normal) : Site := ⟨x.mul u.x,x.mul u.y⟩
def quotient (f : F) (z : Q) : F :=
  let d := z.a*z.a-2*z.b*z.b
  let v := f.mul ⟨z.a,-z.b⟩
  form (v.a.a/d) (v.a.b/d) (v.b.a/d) (v.b.b/d)

/-- The scan is right to left. -/
structure Ear where
  right : List Corner
  c : Corner
  b : Corner
  a : Corner
  left : List Corner

def locate (seen : List Corner) : List Corner → Option Ear
  | c::b::a::tail =>
    if b.n<2 then some ⟨seen,c,b,a,tail⟩ else locate (c::seen) (b::a::tail)
  | _ => none
def rej : List Atom := [strong zero]
def eraseEar (k : Nat) : Nat → List Corner → List Atom
  | 0, _ => []
  | count+1, rev =>
    match locate [] rev with
    | none => []
    | some w =>
      let a := w.a
      let b := w.b
      let c := w.c
      if b.n==0 || (a.out+2)%6 != b.out then rej else
      let u := heading ((sect k a.out+4)%8)
      let v := heading (sect k b.out)
      let d := (u.x.mul v.y).sub (u.y.mul v.x)
      let x := quotient (cross b.mass v) d
      let y := quotient (cross b.mass u).neg d
      let j := act x u
      let h := act y v
      -- Inexact division simply stops adding constraints.
      if d.apart && decide (j.plus h = b.mass) then
        let f := a.used.add x
        let g := b.used.add y
        let a' : Corner := ⟨a.n-1,(a.out+1)%6,a.mass.plus j,f.add g,a.count+b.count+1⟩
        let c' : Corner := { c with n:=c.n-1, mass:=c.mass.plus h }
        [weak x,weak y,weak (cap.sub x),weak (cap.sub y),
         weak ((cap.times (a.count+1:Int)).sub f),
         weak ((cap.times (b.count+1:Int)).sub g)] ++
          eraseEar k count (w.right.reverse ++ c'::a'::w.left)
      else []

def demandTests (k : Nat) (A : Rim) : List (List Atom) :=
  if k<4 then [[]] else
  (readings k A.dirs A.sides A.turns 0).map fun v =>
    eraseEar k A.dirs.length v.reverse

end Disk
