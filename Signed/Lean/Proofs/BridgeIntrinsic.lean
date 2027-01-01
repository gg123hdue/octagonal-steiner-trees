import BridgeReal
import MarkedMinimum
import OctBottle
/-! Induction on smaller *intrinsic* mark subsets. The two sides of every cut are connected inside the same space. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.RealGeometry
open Oct.Lattice
open Oct.Marked (Travel Linked Network weight linked_edge steiner steiner_le)
open Oct.MST (mass bottle)

variable {I X : Type} {d : X → X → ℝ} {site : I → X} {δ : I → I → ℝ}
variable {u v w : X} {a b c e S : ℝ} {l m h : List I}

/-- A connected intrinsic witness to the stated charge in search units.
The prescribed root itself is allowed to be unmarked. -/
def Span (d : X → X → ℝ) (site : I → X) (u : X) (l : List I) (S : ℝ) :=
  ∃ K : List (X × X), (∀ i ∈ l, Linked K u (site i)) ∧ 40*weight d K ≤ S

theorem Span.tip (d : X → X → ℝ) (site : I → X) (i : I) : Span d site (site i) [i] 0 := by
  refine ⟨[],?_,by simp [Marked.weight_nil]⟩
  intro j hj
  have eq : j=i := List.mem_singleton.mp hj
  rw [eq]
  exact Linked.self _ _

theorem Span.extend (p : Span d site v l a)
    (h : 40*d u v ≤ c) : Span d site u l (a+c) := by
  obtain ⟨K,lk,cost⟩ := p
  refine ⟨(u,v)::K,?_,?_⟩
  · intro i hi
    have uv : Linked ((u,v)::K) u v := linked_edge (by simp)
    exact uv.trans ((lk i hi).mono (by intro _ h';exact List.mem_cons_of_mem _ h'))
  · rw [Marked.weight_cons]
    change 40*(d u v+weight d K) ≤ a+c
    linarith

theorem Span.join (p : Span d site u l a) (q : Span d site u m b) :
    Span d site u (l++m) (a+b) := by
  obtain ⟨K,lk,cost⟩ := p
  obtain ⟨H,lh,expense⟩ := q
  refine ⟨K++H,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with left|right
    · exact (lk i left).mono (by intro e he;exact List.mem_append_left _ he)
    · exact (lh i right).mono (by intro e he;exact List.mem_append_right _ he)
  · rw [show weight d (K++H) = weight d K + weight d H by simp [weight]]
    linarith

theorem Span.weaken (p : Span d site u l a) (le : a ≤ b) : Span d site u l b := by
  obtain ⟨K,lk,cost⟩ := p
  exact ⟨K,lk,cost.trans le⟩

theorem Span.bounds [DecidableEq I] [DecidableEq X]
    (p : Span d site u l a) (hd : Travel d) :
    40*steiner d (l.toFinset.image site) ≤ a := by
  obtain ⟨K,lk,cost⟩ := p
  have net : Network (l.toFinset.image site) K := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact (lk i (List.mem_toFinset.mp hi)).symm.trans (lk j (List.mem_toFinset.mp hj))
  linarith only [steiner_le hd net,cost]

/-- The bottleneck still ranges over auxiliary labels, even for a proper
subset of the marks. No flat-level hypothesis is needed here. -/
theorem bottleneck_floor {i j : I} (sep : ∀ i j, i ≠ j → 1 ≤ δ i j)
    (ne : i ≠ j) : 1 ≤ bottle δ i j := by
  by_contra! h
  obtain ⟨t,lt,ht⟩ := exists_between h
  have p := MST.reach_of_lt lt
  clear h lt
  unfold MST.Reach at p
  induction p with
  | refl => exact ne rfl
  | @tail b c _ edge ih =>
    have bc : b=c := by by_contra n; exact not_lt_of_ge (sep b c n) (edge.trans_lt ht)
    subst c
    exact ih ne

section
variable [DecidableEq I] [DecidableEq X]

theorem mass_floor (sym : ∀ i j, δ i j = δ j i)
    (sep : ∀ i j, i ≠ j → 1 ≤ δ i j) (s : Finset I) :
    (s.card:ℝ)-1 ≤ mass (bottle δ) s := by
  have hu := MST.bottle_ultra sym
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.card_insert_of_notMem hx,MST.mass_insert hu,Nat.cast_add,Nat.cast_one]
    rcases t.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨y,hy,fee⟩ := MST.fee_eq (bottle δ) ne x
    have xy : x ≠ y := by rintro rfl;contradiction
    linarith only [fee,bottleneck_floor sep xy,ih]

/-- Ordinary geometric induction on proper mark subsets in the same
intrinsic space. The labels witnessing the bottleneck are not discarded. -/
structure Prior (d : X → X → ℝ) (site : I → X) (δ : I → I → ℝ) (h : List I) : Prop where
  travel : Travel d
  nodup : h.Nodup
  symmetric : ∀ i j, δ i j = δ j i
  separated : ∀ i j, i ≠ j → 1 ≤ δ i j
  smaller : ∀ s : Finset I, s ⊂ h.toFinset →
    alpha * mass (bottle δ) s ≤ steiner d (s.image site)

theorem Prior.budget (prior : Prior d site δ h) (p : Span d site u l a)
    (part : (l++m).Perm h) (nonempty : 0 < m.length) :
    ((l.length:ℝ)-1)*(28+4*r) ≤ a := by
  have nl := (List.nodup_append.mp (part.symm.nodup prior.nodup)).1
  have card := List.toFinset_card_of_nodup nl
  have sub : l.toFinset ⊆ h.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (part.mem_iff.mp (List.mem_append_left _
      (List.mem_toFinset.mp hx)))
  have shorter : l.toFinset ⊂ h.toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    intro eq
    have z := congrArg Finset.card eq
    rw [card,List.toFinset_card_of_nodup prior.nodup,←part.length_eq,List.length_append] at z
    omega
  have val := (mul_le_mul_of_nonneg_left (mass_floor prior.symmetric prior.separated
    l.toFinset) alpha_pos.le).trans (prior.smaller _ shorter)
  rw [card] at val
  rw [show 28+4*r=40*alpha by unfold alpha;ring]
  linarith only [val,p.bounds prior.travel]

end

variable {s t : ℝ} {k : ℕ} {f : Frame r s k} {x y : Tree ℝ}

/-- Every drawn rod is backed by an intrinsic edge. The label list,
not the developed coordinates, distinguishes different occurrences. -/
inductive Lifted (f : Frame r s k) (d : X → X → ℝ) (site : I → X) :
    Tree ℝ → X → List I → Prop where
  | tip (i : I) (j : ℕ) (v : Disk.Idx) :
      Lifted f d site (.mark j v) (site i) [i]
  | fork {l m : List I} {u v w : X} {x y : Tree ℝ} (j : ℕ) (z : Pt ℝ) (a b : ℝ)
      (left : Lifted f d site x v l) (right : Lifted f d site y w m)
      (first : 40*d u v ≤ oct r ((x.root f).minus z))
      (second : 40*d u w ≤ oct r ((y.root f).minus z)) :
      Lifted f d site (.joint j z a b x y) u (l++m)

theorem Lifted.size (p : Lifted f d site x u l) : l.length=x.count := by
  induction p with
  | tip => rfl
  | fork j z a b _ _ _ _ il ir => rw [List.length_append,Tree.count_join,il,ir]

theorem paid_fork (f : Frame r s k) (j : ℕ) (z : Pt ℝ) (a b : ℝ) (x y : Tree ℝ) :
    Tree.paid r ((Tree.joint j z a b x y).rods f) =
      (Tree.paid r (x.rods f)+oct r ((x.root f).minus z)) +
      (Tree.paid r (y.rods f)+oct r ((y.root f).minus z)) := by
  rw [Tree.rods,Tree.paid_append,Tree.paid_append,Tree.paid,Tree.paid,Tree.paid]
  ring

theorem Lifted.span (p : Lifted f d site x u l) : Span d site u l (Tree.paid r (x.rods f)) := by
  induction p with
  | tip i _ _ => exact Span.tip d site i
  | fork j z a b _ _ left right il ir =>
    rw [paid_fork]
    exact (il.extend left).join (ir.extend right)

variable [DecidableEq I] [DecidableEq X]

structure Outside (f : Frame r s k) (d : X → X → ℝ) (site : I → X)
    (h l : List I) (x : Tree ℝ) (u : X) (S e : ℝ) where
  other : List I
  base : X
  nonempty : 0 < other.length
  part : (l++other).Perm h
  trunk : 40*d u base ≤ e
  exterior : Span d site base other (S - Tree.paid r (x.rods f) - e)

theorem Outside.estimate (p : Lifted f d site x u l) (prior : Prior d site δ h)
    (out : Outside f d site h l x u S e) :
    ((x.count:ℝ)-1)*(28+4*r) ≤ Tree.paid r (x.rods f) ∧
    ((h.length:ℝ)-(x.count:ℝ)-1)*(28+4*r) ≤ S - Tree.paid r (x.rods f) - e := by
  have len : h.length = x.count + out.other.length := by
    rw [←out.part.length_eq,List.length_append,p.size]
  have a := prior.budget p.span out.part out.nonempty
  rw [p.size] at a
  have b := prior.budget out.exterior (List.perm_append_comm.trans out.part)
    (by rw [p.size];exact x.count_pos)
  rw [len,Nat.cast_add,add_sub_cancel_left]
  exact ⟨a,b⟩

theorem Lifted.lower (p : Lifted f d site x u l) (prior : Prior d site δ h)
    (out : Outside f d site h l x u S e) : Lower f h.length S x e := by
  induction p generalizing e with
  | tip i j v =>
    intro y c cut
    cases cut
    exact Outside.estimate (.tip i j v) prior out
  | @fork a₁ a₂ u v w x y j z a b il ir first second innerL innerR =>
    intro tree c cut
    cases cut with
    | root => exact Outside.estimate (.fork j z a b il ir first second) prior out
    | left q =>
      refine innerL (e:=oct r ((x.root f).minus z)) ?_ tree c q
      refine ⟨a₂++out.other,u,?_,?_,by rw [prior.travel.sym];exact first,?_⟩
      · rw [List.length_append]
        have := out.nonempty
        omega
      · rw [←List.append_assoc]
        exact out.part
      · apply ((ir.span.extend second).join (out.exterior.extend out.trunk)).weaken
        rw [paid_fork]
        linarith
    | right q =>
      refine innerR (e:=oct r ((y.root f).minus z)) ?_ tree c q
      refine ⟨a₁++out.other,u,?_,?_,by rw [prior.travel.sym];exact second,?_⟩
      · rw [List.length_append]
        have := out.nonempty
        omega
      · rw [←List.append_assoc]
        exact (List.perm_append_comm.append_right _).trans out.part
      · apply ((il.span.extend first).join (out.exterior.extend out.trunk)).weaken
        rw [paid_fork]
        linarith

theorem total_split (f : Frame r s k) (x y : Tree ℝ) :
    total f x y=Tree.paid r (x.rods f)+Tree.paid r (y.rods f)+wire f x y := by
  change Tree.paid r (x.rods f++y.rods f++[(x.root f,y.root f)])=_
  rw [Tree.paid_append,Tree.paid_append,Tree.paid,Tree.paid,wire,add_zero]

theorem intrinsic_cuts (p : Lifted f d site x u l) (q : Lifted f d site y v m)
    (prior : Prior d site δ (l++m)) (trunk : 40*d u v ≤ wire f x y) :
    Lower f (x.count+y.count) (total f x y) x (wire f x y) ∧
    Lower f (x.count+y.count) (total f x y) y (wire f x y) := by
  have len : (l++m).length=x.count+y.count := by rw [List.length_append,p.size,q.size]
  rw [←len]
  constructor
  · refine p.lower prior ⟨m,v,?_,List.Perm.refl _,trunk,?_⟩
    · rw [q.size]
      exact y.count_pos
    · apply q.span.weaken
      rw [total_split]
      linarith
  · refine q.lower prior ⟨l,u,?_,List.perm_append_comm,?_,?_⟩
    · rw [p.size]
      exact x.count_pos
    · rw [prior.travel.sym]
      exact trunk
    · apply p.span.weaken
      rw [total_split]
      linarith

/-- Unweighted local geometry after choosing a cherry. The `Prior`
hypothesis of `physical` only concerns smaller cardinalities. -/
structure UnitPair (f : Frame r s k) (t : ℝ) (x y : Tree ℝ) : Prop where
  mode : Parameters r s t k
  left : x.Pure f true
  right : y.Pure f false
  cherry : x.count=2
  rest : 2≤y.count
  colour : x.col=y.col
  rod : ∃ c : ℝ, 0<c ∧ (y.root f).minus (x.root f) = arm x.col c
  edge : Boundary r t k x y

theorem UnitPair.physical (g : UnitPair f t x y)
    (p : Lifted f d site x u l) (q : Lifted f d site y v m)
    (prior : Prior d site δ (l++m)) (trunk : 40*d u v ≤ wire f x y) :
    Physical f t x y := by
  obtain ⟨a,b⟩ := intrinsic_cuts p q prior trunk
  exact ⟨g.mode,g.left,g.right,g.cherry,g.rest,g.colour,g.rod,g.edge,a,b⟩

theorem intrinsic_network (p : Lifted f d site x u l) (q : Lifted f d site y v m)
    (travel : Travel d) (trunk : 40*d u v ≤ wire f x y) :
    steiner d ((l++m).toFinset.image site) ≤ length (unitDrawing f x y) := by
  have h : Span d site u (l++m) (total f x y) := by
    rw [total_split,add_assoc]
    exact p.span.join (q.span.extend trunk)
  linarith only [h.bounds travel,unit_cost f x y]

theorem UnitPair.six_or_strict (g : UnitPair f t x y)
    (p : Lifted f d site x u l) (q : Lifted f d site y v m)
    (prior : Prior d site δ (l++m)) (trunk : 40*d u v ≤ wire f x y) :
    alpha * ((((l++m).toFinset.card):ℝ) - 1) < length (unitDrawing f x y) ∨
      ((l++m).toFinset.card=6 ∧ s=1 ∧ (k=6 ∨ k=7) ∧
       length (unitDrawing f x y) = 5*alpha ∧ Move (orient k) ∧
       Same ((unitDrawing f x y).map (align k (unitPoint (f.atIdx x.start)))) six) := by
  rw [List.toFinset_card_of_nodup prior.nodup,List.length_append,p.size,q.size]
  exact unit_six_or_strict (g.physical p q prior trunk)

end Oct.Bridge.RealGeometry
