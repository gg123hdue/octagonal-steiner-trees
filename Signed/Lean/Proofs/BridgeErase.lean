import BridgeResolve
/- Projection through every successful deletion, independent of
the fuel bound and of any assumed order of geometric shelling. -/
open Std Lean.Grind Disk
set_option autoImplicit false
namespace Oct.Bridge
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t : R}

structure Entry where
  geometric : Slice
  register : Corner

variable {k : Nat} {M : Mesh r} {a b c : Slice} {x y z : Corner}
def joins (a : Entry) : List Entry → Prop
  | [] => True
  | b::_ => Joined b.geometric a.geometric
def Chain (M : Mesh r) (t : R) (k : Nat) : List Entry → Prop
  | [] => True
  | a::xs => Aligned M t k a.geometric a.register ∧ joins a xs ∧ Chain M t k xs

theorem Chain.tail (xs : List Entry) {ys : List Entry}
    (h : Chain M t k (xs++ys)) : Chain M t k ys := by
  induction xs with
  | nil => exact h
  | cons x _ ih => exact ih h.2.2
theorem Chain.splice (p : List Entry) {v w : Entry} {xs ys : List Entry}
    (h : Chain M t k (p++v::xs)) (g : Chain M t k (w::ys))
    (idx : v.geometric.i=w.geometric.i) (next : v.geometric.hi=w.geometric.hi) :
    Chain M t k (p++w::ys) := by
  induction p with
  | nil => exact g
  | cons a p ih =>
    refine ⟨h.1,?_,ih h.2.2⟩
    cases p with
    | nil =>
      have adj : Joined v.geometric a.geometric := h.2.1
      exact ⟨next ▸ adj.out,idx ▸ adj.back⟩
    | cons => exact h.2.1

def Tracks (M : Mesh r) (t : R) (k : Nat) (xs : List Corner) : Prop :=
  ∃ p : List Entry, p.map Entry.register=xs ∧ Chain M t k p

theorem register_split {p : List Entry} {ys zs : List Corner}
    (q : p.map Entry.register=ys++zs) :
    ∃ l u, p=l++u ∧ l.map Entry.register=ys ∧ u.map Entry.register=zs := by
  induction ys generalizing p with
  | nil => exact ⟨[],p,rfl,rfl,q⟩
  | cons x xs ih =>
    cases p with
    | nil => contradiction
    | cons a p =>
      obtain ⟨m,n⟩ := List.cons.inj q
      obtain ⟨l,u,d,z,w⟩ := ih n
      exact ⟨a::l,u,by rw [d];rfl,by rw [List.map_cons,z,m],w⟩

theorem locate_data (p xs : List Corner) {q : Ear} (h : locate p xs = some q) :
    p.reverse++xs = q.right.reverse ++ q.c::q.b::q.a::q.left ∧ q.b.n<2 := by
  match xs with
  | [] | [_] | [_,_] => simp [locate] at h
  | c::b::a::rest =>
    rw [locate] at h
    split at h
    next he =>
      cases h
      exact ⟨rfl,he⟩
    next =>
      obtain ⟨v,w⟩ := locate_data (c::p) (b::a::rest) h
      exact ⟨by simpa using v,w⟩
termination_by xs.length

theorem Tracks.witness {p u : List Corner}
    (ok : Tracks M t k (p++z::y::x::u)) (hy : y.n<2) :
    ∃ pre post a b c,
      List.map Entry.register pre=p ∧ List.map Entry.register post=u ∧
      Chain M t k (pre++⟨c,z⟩::⟨b,y⟩::⟨a,x⟩::post) ∧ Triangle M t k a b c x y z := by
  obtain ⟨w,e,h⟩ := ok
  obtain ⟨pre,v,hv,ep,ev⟩ := register_split e
  subst w
  match v with
  | [] | [_] | [_,_] => simp at ev
  | ⟨c,z'⟩::⟨b,y'⟩::⟨a,x'⟩::post =>
    simp only [List.map_cons,List.cons.injEq] at ev
    obtain ⟨rfl,rfl,rfl,eq⟩ := ev
    have d := Chain.tail pre h
    exact ⟨pre,post,a,b,c,ep,eq,h,
      ⟨d.2.2.2.2.1,d.2.2.1,d.1,d.2.2.2.1,d.2.1,hy⟩⟩

theorem replaceRegistered {pre post : List Entry}
    (q : Triangle M t k a b c x y z)
    (h : Chain M t k (pre++⟨c,z⟩::⟨b,y⟩::⟨a,x⟩::post))
    {X Y : F} (hr : r*r=2)
    (hx : eval r t X = M.w a.i b.i) (hy : eval r t Y = M.w b.i c.i) :
    Tracks M t k (pre.map Entry.register ++ zUpdate k y z Y :: xUpdate k x y X Y ::
      post.map Entry.register) := by
  obtain ⟨l,u,av,cv⟩ := q.update hr hx hy
  let v : Entry := ⟨a.right c.i l,xUpdate k x y X Y⟩
  let w : Entry := ⟨c.left a.i u,zUpdate k y z Y⟩
  refine ⟨pre++w::v::post,by rw [List.map_append];rfl,Chain.splice pre h ?_ rfl rfl⟩
  have d : Chain M t k (⟨a,x⟩::post) := (Chain.tail pre h).2.2.2.2 
  refine ⟨cv,⟨rfl,rfl⟩,av,?_,d.2.2⟩
  cases post with
  | nil => exact True.intro
  | cons a rest => exact ⟨d.2.1.out,d.2.1.back⟩

theorem Tracks.passes (hr : r*r=2) (n : Nat) {xs : List Corner}
    (p : Tracks M t k xs) :
    Realizes r t (eraseEar k n xs) := by
  induction n generalizing xs with
  | zero => exact realizes_nil r t
  | succ n ih =>
    rw [eraseEar]
    cases h : locate [] xs with
    | none => exact realizes_nil r t
    | some w =>
      obtain ⟨hxs,low⟩ := locate_data [] xs h
      change xs=w.right.reverse++w.c::w.b::w.a::w.left at hxs
      rw [hxs] at p
      obtain ⟨pre,post,a,b,c,eq₁,eq₂,live,q⟩ := p.witness low
      obtain ⟨_,_,_,_,_,code⟩ := q.cut
      let i := inward k w.a
      let j := outward k w.b
      let d := (i.x.mul j.y).sub (i.y.mul j.x)
      let X := quotient (cross w.b.mass j) d
      let Y := quotient (cross w.b.mass i).neg d
      have er : ¬(w.b.n==0 || (w.a.out+2)%6 != w.b.out) = true := by
        simp [q.one.1,code]
      change Realizes r t (if w.b.n==0 || (w.a.out+2)%6 != w.b.out then rej else
        if d.apart && decide ((act X i).plus (act Y j) = w.b.mass) then
          tests w.a w.b X Y ++ eraseEar k n
            (w.right.reverse++zUpdate k w.b w.c Y::xUpdate k w.a w.b X Y::w.left)
        else [])
      rw [ite_eq_right er]
      split
      next succ =>
        obtain ⟨sep,evalZ⟩ := Bool.and_eq_true_iff.mp succ
        obtain ⟨hx,hy⟩ := solved hr sep (of_decide_eq_true evalZ) q.balance
        have rem := replaceRegistered q live hr hx hy
        rw [eq₁,eq₂] at rem
        intro row use
        rcases List.mem_append.mp use with fst|snd
        · exact q.funded hx hy row fst
        · exact ih rem row snd
      next => exact realizes_nil r t

end Oct.Bridge
