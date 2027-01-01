import ContactEdges
/- Equality pressures, with all masses scaled by 20. At each end of
   the contact graph a spanning tree has a double attachment, a single
   attachment without the base, or a single attachment with the base.
   The other three edges are 13,23,24. -/
open Std Lean.Grind
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Disk.Laws
open Lean.Grind.OrderedRing
attribute [local instance] Semiring.natCast Ring.intCast

inductive Wing where
  | both
  | solo (b : Bool)
  | linked (b : Bool)
  deriving DecidableEq, Repr

def twin : Wing → Bool
  | .both => true
  | _ => false

def loose : Wing → Bool
  | .solo _ => true
  | _ => false

def only (i : Bool) : Wing → Bool
  | .both => false
  | .linked j | .solo j => i==j

def attach (i : Bool) (e : Wing) := twin e || only i e
def base (e : Wing) := !(twin e || loose e)
def link (i : Bool) (e : Wing) := decide (e = .linked i)

structure Tree where
  l : Wing
  a : Bool
  b : Bool
  c : Bool
  r : Wing
  deriving DecidableEq, Repr

/-- A spanning tree uses 5 edges. Its two end triangles each use
    one or two. With a lone edge the isolated part needs 13 (left)
    or 24 (right). These tests are also sufficient in this graph. -/
def valid (t : Tree) : Bool :=
  (!loose t.l || t.a) && (!loose t.r || t.c) &&
    (t.a.toNat + t.b.toNat + t.c.toNat == 1 + (loose t.l).toNat + (loose t.r).toNat)

def codes (t : Tree) : List Bool :=
  [attach false t.l,attach true t.l,base t.l,t.a,t.b,t.c,
   base t.r,attach false t.r,attach true t.r]

def shapes := [Wing.both,.solo false,.solo true,.linked false,.linked true]
def allTrees :=
  let bits := [false,true]
  (shapes.flatMap fun l => shapes.flatMap fun r =>
    bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => Tree.mk l a b c r).filter valid

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r : R}

abbrev Law (R : Type) := List (Tree × R)
def weight (xs : Law R) (f : Tree → Bool) : R :=
  match xs with
  | [] => 0
  | (t,w)::ys => (if f t then w else 0) + weight ys f

def supported (xs : Law R) := ∀ t ∈ xs, valid t.1 = true ∧ 0 < t.2
structure OK (r : R) (xs : Law R) : Prop where
  trees : supported xs
  total : weight xs (fun _ => true) = 14+2*r
  left : ∀ i, weight xs (fun t => attach i t.l) = 10
  right : ∀ i, weight xs (fun t => attach i t.r) = 10
  e12 : weight xs (fun t => base t.l) = 5+5*r
  e34 : weight xs (fun t => base t.r) = 5+5*r
  e13 : weight xs Tree.a = 5
  e23 : weight xs Tree.b = 10
  e24 : weight xs Tree.c = 5

variable {xs ys : Law R}
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem reorder (p : xs.Perm ys) (f : Tree → Bool) : weight xs f = weight ys f := by
  induction p with
  | nil => rfl
  | cons z _ ih => cases z; simp only [weight,ih]
  | swap v w l => cases v; cases w; simp only [weight]; grind
  | trans _ _ p q => exact p.trans q

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem OK.perm (h : OK r xs) (p : xs.Perm ys) : OK r ys := by
  refine ⟨fun t ht => h.trees t (p.mem_iff.mpr ht),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (reorder p _).symm.trans h.total
  · intro i; exact (reorder p _).symm.trans (h.left i)
  · intro i; exact (reorder p _).symm.trans (h.right i)
  · exact (reorder p _).symm.trans h.e12
  · exact (reorder p _).symm.trans h.e34
  · exact (reorder p _).symm.trans h.e13
  · exact (reorder p _).symm.trans h.e23
  · exact (reorder p _).symm.trans h.e24

structure EndLaw (r : R) (xs : Law R) (side : Tree → Wing) : Prop where
  both : weight xs (fun t => twin (side t)) = 6-2*r
  solo : weight xs (fun t => loose (side t)) = 3-r
  single : ∀ i, weight xs (fun t => only i (side t)) = 4+2*r

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem end_law (h : OK r xs) (side : Tree → Wing)
    (w1 : ∀ i, weight xs (fun t => attach i (side t)) = 10)
    (w2 : weight xs (fun t => base (side t)) = 5+5*r) : EndLaw r xs side := by
  have calc₁ : ∀ ys : Law R,
      weight ys (fun t => twin (side t)) + weight ys (fun _ => true) =
      weight ys (fun t => attach false (side t)) + weight ys (fun t => attach true (side t)) := by
    intro ys
    induction ys with
    | nil => simp only [weight] <;> grind
    | cons z _ ih =>
      rcases z with ⟨p,w⟩
      cases hz : side p
      case' solo i => cases i
      case' linked i => cases i
      all_goals simp only [weight,hz,attach,only,twin] at ih ⊢ <;> grind
  have calc₂ : ∀ ys : Law R,
      weight ys (fun t => twin (side t)) + weight ys (fun t => loose (side t))
       + weight ys (fun t => base (side t)) = weight ys (fun _ => true) := by
    intro ys
    induction ys with
    | nil => simp only [weight] <;> grind
    | cons z _ ih =>
      rcases z with ⟨p,w⟩
      cases hz : side p <;> simp only [weight,hz,base,loose,twin] at ih ⊢ <;> grind
  have calc₃ : ∀ (i : Bool) (ys : Law R),
      weight ys (fun t => twin (side t)) + weight ys (fun t => only i (side t)) =
      weight ys (fun t => attach i (side t)) := by
    intro i ys
    induction ys with
    | nil => simp only [weight] <;> grind
    | cons z _ ih =>
      rcases z with ⟨p,w⟩
      cases hz : side p <;> simp only [weight,hz,only,twin,attach] at ih ⊢ <;> grind
  have a := calc₁ xs
  have b := calc₂ xs
  rw [h.total,w1,w1] at a
  rw [h.total,w2] at b
  refine ⟨by grind,by grind,?_⟩
  intro i
  have c := calc₃ i xs
  rw [w1] at c
  grind

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem OK.west (h : OK r xs) : EndLaw r xs Tree.l := end_law h _ h.left h.e12
omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem OK.east (h : OK r xs) : EndLaw r xs Tree.r := end_law h _ h.right h.e34

theorem pick {f : Tree → Bool} (e : 0 < weight xs f) :
    ∃ z ∈ xs, f z.1 = true := by
  induction xs with
  | nil => simp [weight] at e; grind
  | cons z ys ih =>
    by_cases a : f z.1 = true
    · exact ⟨z,by simp,a⟩
    rcases z with ⟨t,w⟩
    simp only [weight,a] at e
    obtain ⟨x,hx,kx⟩ := ih (by grind)
    exact ⟨x,List.mem_cons_of_mem _ hx,kx⟩

theorem escape (h : supported xs) (f g k : Tree → Bool)
    (diff : weight xs g + weight xs k < weight xs f) :
    ∃ z ∈ xs, f z.1 = true ∧ g z.1 = false ∧ k z.1 = false := by
  induction xs with
  | nil => simp only [weight] at diff; grind
  | cons z ys ih =>
    rcases z with ⟨t,w⟩
    by_cases b : f t = true ∧ g t = false ∧ k t = false
    · exact ⟨(t,w),by simp,b⟩
    have tail : supported ys := fun _ l => h _ (List.mem_cons_of_mem _ l)
    have pos : 0<w := (h (t,w) (by simp)).2
    simp only [weight] at diff
    obtain ⟨x,hx,m⟩ := ih tail (by grind)
    exact ⟨x,List.mem_cons_of_mem _ hx,m⟩

theorem perm_le {A : Type} {l m : List A} (d : l.Nodup) (s : l ⊆ m)
    (k : m.length ≤ l.length) : m.Perm l := by
  induction l generalizing m with
  | nil =>
    cases m
    · exact .nil
    · simp at k
  | cons a l ih =>
    obtain ⟨w,u⟩ := List.nodup_cons.mp d
    obtain ⟨f,g,rfl⟩ := List.mem_iff_append.mp (s List.mem_cons_self)
    have p : (f ++ a :: g).Perm (a :: (f ++ g)) := List.perm_middle
    apply p.trans
    apply List.Perm.cons
    refine ih u ?_ ?_
    · intro b hb
      have z := List.mem_cons.mp (p.mem_iff.mp (s (List.mem_cons_of_mem _ hb)))
      exact z.resolve_left (by intro hz; subst b; contradiction)
    · rw [p.length_eq] at k
      simp only [List.length_cons] at k
      omega

theorem small (hr : r*r=2) (hp : 0≤r) (h : OK r xs) (n : xs.length≤5) :
    ∃ p q x y z : Tree × R, ∃ i j : Bool,
    xs.Perm [p,q,x,y,z] ∧ p.1.l=.both ∧ q.1.l=.solo j ∧
    x.1.l=.linked i ∧ y.1.l=.linked i ∧ z.1.l=.linked (!i) ∧
    x.1.a=true ∧ y.1.a=false ∧ z.1.a=false := by
  have hi : 0 ≤ -4+3*r := by
    have q := sign_correct r hr hp ⟨-4,3⟩ (by decide)
    simp only [value] at q
    grind
  have h₀ : 0<3*r-4 := by
    have q := value_ne r hr ⟨-4,3⟩ (by decide)
    simp only [value] at q
    grind
  have h₁ : r<2 := by
    apply Classical.byContradiction
    intro hx
    have q := mul_nonneg hp (show 0≤r-2 by grind)
    grind
  obtain ⟨p,pm,pb⟩ := pick (show 0<weight xs (fun t => twin t.l) by rw [h.west.both]; grind)
  obtain ⟨q,qm,qb⟩ := pick (show 0<weight xs (fun t => loose t.l) by rw [h.west.solo]; grind)
  obtain ⟨x,xm,xa,xd,xh⟩ := escape h.trees Tree.a (fun t => twin t.l) (fun t => loose t.l)
    (by rw [h.west.both,h.west.solo,h.e13]; grind)
  have pl : p.1.l = .both := by cases k : p.1.l <;> simp [twin,k] at pb ⊢
  obtain ⟨j,ql⟩ : ∃ j, q.1.l=.solo j := by cases k : q.1.l <;> simp [loose,k] at qb ⊢
  obtain ⟨i,xl⟩ : ∃ i, x.1.l=.linked i := by
    cases k : x.1.l <;> simp [twin,loose,k] at xd xh ⊢
  have spare : ∀ b, ∃ w ∈ xs, w.1.l=.linked b ∧ w.1.a=false := by
    intro b
    obtain ⟨w,m,f,s,a⟩ := escape h.trees (fun t => only b t.l) (fun t => loose t.l) Tree.a
      (by rw [h.west.single,h.west.solo,h.e13]; grind)
    refine ⟨w,m,?_,a⟩
    cases k : w.1.l <;> simp [k,only,loose] at f s ⊢
    all_goals grind
  obtain ⟨y,ym,yl,ya⟩ := spare i
  obtain ⟨z,zm,zl,za⟩ := spare (!i)
  refine ⟨p,q,x,y,z,i,j,?_,pl,ql,xl,yl,zl,xa,ya,za⟩
  apply perm_le
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    cases i <;> grind
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil] at ha
    grind
  · exact n

theorem lower (hr : r*r=2) (hp : 0≤r) (h : OK r xs) : 5 ≤ xs.length := by
  by_cases c : xs.length≤5
  · obtain ⟨_,_,_,_,_,_,_,p,_⟩ := small hr hp h c
    rw [p.length_eq]
    simp
  omega

variable {p q x y z : Tree × R} {i j : Bool}

def shapeMass (r : R) (double same : Bool) (a b m n w : R) : Prop :=
  let d := 2+r
  let h := 3-r
  let g := if double then 2*h else 0
  let k := if same then h else 0
  a=2*h ∧ b=h ∧ m=d-g ∧ n=d+g-k ∧ w=2*d-h+k

theorem masses (ok : OK r [p,q,x,y,z]) (pl : p.1.l=.both) (ql : q.1.l=.solo j)
    (xl : x.1.l=.linked i) (yl : y.1.l=.linked i) (zl : z.1.l=.linked (!i))
    (xa : x.1.a=true) (ya : y.1.a=false) (za : z.1.a=false) :
    shapeMass r p.1.a (i==j) p.2 q.2 x.2 y.2 z.2 := by
  have qa : q.1.a=true := by
    have f := (ok.trees q (by simp)).1
    simp [valid,ql,loose] at f
    exact f.1.1
  have u := ok.west.both
  have v := ok.west.solo
  have a := ok.west.single i
  have b := ok.west.single (!i)
  have c := ok.e13
  simp only [weight,pl,ql,xl,yl,zl,xa,ya,za,qa,twin,loose,only] at u v a b c
  unfold shapeMass
  cases i <;> cases j <;> grind

theorem range_r (hr : r*r=2) (hp : 0≤r) : 4<3*r ∧ 2*r<3 := by
  have a := sign_correct r hr hp ⟨-4,3⟩ (by decide)
  have b := value_ne r hr ⟨-4,3⟩ (by decide)
  have c := sign_correct r hr hp ⟨3,-2⟩ (by decide)
  have d := value_ne r hr ⟨3,-2⟩ (by decide)
  simp only [value] at a b c d
  grind

theorem small_sums {a b m n w : R} {v k : Bool}
    (h : 4<3*r ∧ 2*r<3) (shape : shapeMass r v k a b m n w)
    (c e f g j : Bool)
    (test : (if c then a else 0)+(if e then b else 0)+
      (if f then m else 0)+(if g then n else 0)+(if j then w else 0) = 3-r ∨
      (if c then a else 0)+(if e then b else 0)+
      (if f then m else 0)+(if g then n else 0)+(if j then w else 0) = 6-2*r) :
    f=false ∧ g=false ∧ j=false := by
  unfold shapeMass at shape
  grind (branches := 500)

theorem mate {v k : Bool} (h : 4<3*r ∧ 2*r<3)
    (ok : OK r [p,q,x,y,z]) (shape : shapeMass r v k p.2 q.2 x.2 y.2 z.2) :
    p.1.r=.both ∧ ∃ a b c f, q.1.r=.solo a ∧ x.1.r=.linked b ∧
      y.1.r=.linked c ∧ z.1.r=.linked f := by
  have w := ok.east.both
  have s := ok.east.solo
  simp only [weight] at w s
  have d := small_sums h shape (twin p.1.r) (twin q.1.r) (twin x.1.r) (twin y.1.r)
    (twin z.1.r) (Or.inr (by grind))
  have e := small_sums h shape (loose p.1.r) (loose q.1.r) (loose x.1.r) (loose y.1.r)
    (loose z.1.r) (Or.inl (by grind))
  have ra : twin p.1.r=true := by unfold shapeMass at shape; grind
  have rb : loose q.1.r=true := by unfold shapeMass at shape; grind
  have islinked : ∀ t : Wing, twin t=false → loose t=false → ∃ b, t=.linked b := by
    intro t
    cases t <;> simp [twin,loose]
  obtain ⟨b,hb⟩ := islinked _ d.1 e.1
  obtain ⟨c,hc⟩ := islinked _ d.2.1 e.2.1
  obtain ⟨f,hf⟩ := islinked _ d.2.2 e.2.2
  obtain ⟨a,ha⟩ : ∃ a,q.1.r=.solo a := by cases l : q.1.r <;> simp [l,loose] at rb ⊢
  refine ⟨?_,a,b,c,f,ha,hb,hc,hf⟩
  cases l : p.1.r <;> simp [l,twin] at ra ⊢

def crossOnly (a b c : Bool) := (a=true ∧ b=false ∧ c=false) ∨
  (a=false ∧ b=true ∧ c=false) ∨ (a=false ∧ b=false ∧ c=true)

theorem crossing {t : Tree} (v : valid t=true)
    (l : loose t.l=false) (s : loose t.r=false) : crossOnly t.a t.b t.c := by
  simp [valid,l,s] at v
  cases a : t.a <;> cases b : t.b <;> cases c : t.c <;> simp [a,b,c,crossOnly] at v ⊢

theorem triple {t : Tree} (v : valid t=true)
    (l : loose t.l=true) (s : loose t.r=true) : t.a=true ∧ t.b=true ∧ t.c=true := by
  simp [valid,l,s] at v
  cases a : t.a <;> cases b : t.b <;> cases c : t.c <;> simp [a,b,c] at v ⊢

theorem fixed {k : Bool} (h : 4<3*r ∧ 2*r<3)
    (shape : shapeMass r p.1.a k p.2 q.2 x.2 y.2 z.2)
    (cp : crossOnly p.1.a p.1.b p.1.c)
    (cx : crossOnly x.1.a x.1.b x.1.c)
    (xc : x.1.a=true) (qc : q.1.c=true) (sum : weight [p,q,x,y,z] Tree.c = 5) :
    p.1.a=false ∧ p.1.c=false ∧ k=false ∧ y.1.c=true ∧ z.1.c=false := by
  simp only [weight,qc] at sum
  have c : x.1.c=false := by unfold crossOnly at cx; grind
  have pc : p.1.a=true → p.1.c=false := by unfold crossOnly at cp; grind
  unfold shapeMass at shape
  grind (branches := 400)

theorem east_attachments (h : 4<3*r ∧ 2*r<3)
    (shape : shapeMass r false false p.2 q.2 x.2 y.2 z.2)
    {a b c f : Bool} (pr : p.1.r=.both) (qr : q.1.r=.solo a)
    (xr : x.1.r=.linked b) (yr : y.1.r=.linked c) (zr : z.1.r=.linked f)
    (sum : weight [p,q,x,y,z] (fun t => only a t.r) = 4+2*r) :
    b=(!a) ∧ c=(!a) ∧ f=a := by
  simp only [weight,pr,qr,xr,yr,zr,only] at sum
  unfold shapeMass at shape
  cases a <;> cases b <;> cases c <;> cases f <;> simp at sum ⊢ <;> grind

def canonicalLaw (r : R) (l s : Bool) : Law R :=
  [(⟨.both,false,true,false,.both⟩,6-2*r),
   (⟨.solo l,true,true,true,.solo s⟩,3-r),
   (⟨.linked (!l),true,false,false,.linked (!s)⟩,2+r),
   (⟨.linked (!l),false,false,true,.linked (!s)⟩,2+r),
   (⟨.linked l,false,true,false,.linked s⟩,1+3*r)]

omit [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem identify {a : Tree × R} {t : Tree} {v : R} (l : a.1.l=t.l)
    (r : a.1.r=t.r) (p : a.1.a=t.a) (q : a.1.b=t.b) (s : a.1.c=t.c)
    (w : a.2=v) : a=(t,v) := by
  rcases a with ⟨⟨_,_,_,_,_⟩,_⟩
  cases t
  simp only [Prod.mk.injEq,Tree.mk.injEq] at *
  grind

theorem classify (hr : r*r=2) (hp : 0≤r) (o : OK r xs) (n : xs.length≤5) :
    ∃ l s, xs.Perm (canonicalLaw r l s) := by
  obtain ⟨p,q,x,y,z,i,j,perm,pl,ql,xl,yl,zl,xa,ya,za⟩ := small hr hp o n
  have h := range_r hr hp
  have ok := o.perm perm
  have shape := masses ok pl ql xl yl zl xa ya za
  obtain ⟨pr,a,b,c,f,qr,xr,yr,zr⟩ := mate h ok shape
  have cp := crossing (ok.trees p (by simp)).1 (by rw [pl]; rfl) (by rw [pr]; rfl)
  have cq := triple (ok.trees q (by simp)).1 (by rw [ql]; rfl) (by rw [qr]; rfl)
  have cx := crossing (ok.trees x (by simp)).1 (by rw [xl]; rfl) (by rw [xr]; rfl)
  have cy := crossing (ok.trees y (by simp)).1 (by rw [yl]; rfl) (by rw [yr]; rfl)
  have cz := crossing (ok.trees z (by simp)).1 (by rw [zl]; rfl) (by rw [zr]; rfl)
  obtain ⟨pa,pc,ij,yc,zc⟩ := fixed h shape cp cx xa cq.2.2 ok.e24
  rw [pa,ij] at shape
  obtain ⟨ab,ac,af⟩ := east_attachments h shape pr qr xr yr zr (ok.east.single a)
  have w : i=(!j) := by cases i <;> cases j <;> grind
  have w' : (!i)=j := by rw [w]; simp
  rw [w] at xl yl
  rw [w'] at zl
  rw [ab] at xr
  rw [ac] at yr
  rw [af] at zr
  refine ⟨j,a,?_⟩
  have result : [p,q,x,y,z] = canonicalLaw r j a := by
    unfold shapeMass at shape
    unfold crossOnly at cp cx cy cz
    simp only [canonicalLaw,List.cons.injEq]
    refine ⟨?_,?_,?_,?_,?_,True.intro⟩
    · apply identify pl pr pa _ pc <;> grind
    · apply identify ql qr cq.1 cq.2.1 cq.2.2 <;> grind
    · apply identify xl xr xa <;> grind
    · apply identify yl yr ya _ yc <;> grind
    · apply identify zl zr za _ zc <;> grind
  rw [←result]
  exact perm

theorem feasible (hr : r*r=2) (hp : 0≤r) (l s : Bool) : OK r (canonicalLaw r l s) := by
  have range := range_r hr hp
  constructor
  · intro t h
    simp only [canonicalLaw,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl) <;> exact ⟨by rfl,by dsimp; grind⟩
  · simp only [canonicalLaw,weight]; grind
  · intro i; cases i <;> cases l <;> simp [canonicalLaw,weight,attach,twin,only] <;> grind
  · intro i; cases i <;> cases s <;> simp [canonicalLaw,weight,attach,twin,only] <;> grind
  all_goals simp [canonicalLaw,weight,base,twin,loose] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem unique (r : R) {i j l s : Bool} (eq : (canonicalLaw r i j).Perm (canonicalLaw r l s)) :
    i=l ∧ j=s := by
  have z : (⟨.solo i,true,true,true,.solo j⟩,3-r) ∈ canonicalLaw r i j := by simp [canonicalLaw]
  have hz := eq.mem_iff.mp z
  simpa [canonicalLaw] using hz

theorem iff_minimal (hr : r*r=2) (hp : 0≤r) :
    OK r xs ∧ xs.length=5 ↔ ∃ l s, xs.Perm (canonicalLaw r l s) := by
  constructor
  · rintro ⟨ok,eq⟩
    exact classify hr hp ok (by omega)
  · rintro ⟨l,s,p⟩
    exact ⟨(feasible hr hp l s).perm p.symm, by rw [p.length_eq]; simp [canonicalLaw]⟩

#print axioms Disk.Laws.lower
#print axioms Disk.Laws.unique
#print axioms Disk.Laws.iff_minimal
end Disk.Laws
