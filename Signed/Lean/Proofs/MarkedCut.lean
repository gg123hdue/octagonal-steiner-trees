import MarkedPaths

/-!
Deletion of faces, retractions and separation at a common point.
A joining path splits into two projected paths with no loss. This proves
the required inequality for arbitrary finite networks, before taking infima.
-/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked

variable {X F E L R : Type*} [PseudoMetricSpace E]
variable {dev : X → E} {face : F → Set X} {x y : X}
variable {l : List F} {c : ℝ}

/-- Inclusion or subdivision does not remove any old same-face step. -/
theorem Route.enlarge {large : L → Set X}
    (h : Route face dev x y l c) (inc : ∀ i, ∃ j, face i ⊆ large j) :
    ∃ k, Route large dev x y k c := by
  induction h with
  | nil => exact ⟨[],.nil _⟩
  | step i hx hz _ ih =>
    obtain ⟨j,hj⟩ := inc i
    obtain ⟨a,p⟩ := ih
    exact ⟨j::a,.step j (hj hx) (hj hz) p⟩

theorem Joined.enlarge {large : L → Set X}
    (h : Joined face dev x y) (inc : ∀ i, ∃ j, face i ⊆ large j) :
    Joined large dev x y ∧ intrinsic large dev x y ≤ intrinsic face dev x y := by
  constructor
  · obtain ⟨l,c,p⟩ := h
    obtain ⟨k,q⟩ := p.enlarge inc
    exact q.joined
  · apply h.lower
    intro l c p
    obtain ⟨k,q⟩ := p.enlarge inc
    exact q.bound

/-- A map with a short replacement in the retained space for each one-face step
does not increase the intrinsic distance. The replacement may turn at any
number of intermediate points. -/
theorem Joined.short_map {Y J D : Type*} [PseudoMetricSpace D]
    {f : J → Set Y} {g : Y → D} (h : Joined face dev x y) (r : X → Y)
    (short : ∀ i a b, a ∈ face i → b ∈ face i →
      Joined f g (r a) (r b) ∧ intrinsic f g (r a) (r b) ≤ dist (dev a) (dev b)) :
    Joined f g (r x) (r y) ∧ intrinsic f g (r x) (r y) ≤ intrinsic face dev x y := by
  have each : ∀ {a b k t}, Route face dev a b k t →
      Joined f g (r a) (r b) ∧ intrinsic f g (r a) (r b) ≤ t := by
    intro a b k t p
    induction p with
    | nil => exact ⟨.refl _ _ _,le_of_eq (intrinsic_self _ _ _)⟩
    | step i ha hb _ ih =>
      obtain ⟨j,w⟩ := short i _ _ ha hb
      exact ⟨j.trans ih.1,(j.triangle ih.1).trans (add_le_add w ih.2)⟩
  refine ⟨?_,h.lower fun p => (each p).2⟩
  obtain ⟨a,t,p⟩ := h
  exact (each p).1

/-- Graphs are finite lists of edges. Keeping repeated and collapsed edges makes
retraction and the length comparison valid without a shape convention. -/
def weight {Y : Type*} (d : Y → Y → ℝ) (K : List (Y × Y)) : ℝ :=
  (K.map fun e => d e.1 e.2).sum

def push {Y : Type*} (r : X → Y) (K : List (X × X)) : List (Y × Y) :=
  K.map fun e => (r e.1,r e.2)

theorem weight_mono {Y : Type*} {d : X → X → ℝ} {δ : Y → Y → ℝ}
    (r : X → Y) (K : List (X × X))
    (h : ∀ e ∈ K, δ (r e.1) (r e.2) ≤ d e.1 e.2) :
    weight δ (push r K) ≤ weight d K := by
  induction K with
  | nil => exact le_rfl
  | cons a k ih =>
    simp only [push,weight,List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun e he => h e (List.mem_cons_of_mem _ he))

/-- Connectivity by cuts. Every predicate constant on each listed edge
must take the same value at linked points. -/
def Linked (K : List (X × X)) (x y : X) : Prop :=
  ∀ P : X → Prop, (∀ e ∈ K, P e.1 ↔ P e.2) → (P x ↔ P y)

theorem Linked.push {Y : Type*} {K : List (X × X)} (h : Linked K x y) (r : X → Y) :
    Linked (push r K) (r x) (r y) := by
  intro P hp
  exact h (fun z => P (r z)) fun e he => hp (r e.1,r e.2)
    (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem Linked.trans {K : List (X × X)} {z : X} (h : Linked K x y) (g : Linked K y z) :
    Linked K x z := fun P a => (h P a).trans (g P a)

theorem Linked.symm {K : List (X × X)} (h : Linked K x y) :
    Linked K y x := fun P a => (h P a).symm

theorem linked_edge {K : List (X × X)} (h : (x,y) ∈ K) : Linked K x y :=
  fun _ hp => hp (x,y) h

/-- Every face is assigned to a side. No openness, injectivity, or
nondegeneracy of a face is assumed. -/
structure Cut (face : F → Set X) (left : L → Set X) (right : R → Set X)
    (p : X) (r s : X → X) : Prop where
  side : ∀ i,
    (∃ j, face i ⊆ left j ∧ ∀ z ∈ face i, r z = z ∧ s z = p) ∨
    (∃ j, face i ⊆ right j ∧ ∀ z ∈ face i, s z = z ∧ r z = p)

variable {left : L → Set X} {right : R → Set X} {p : X} {r s : X → X}

theorem Cut.project (a : Cut face left right p r s) (h : Route face dev x y l c) :
    ∃ k u m v, Route left dev (r x) (r y) k u ∧ Route right dev (s x) (s y) m v ∧
       u + v = c := by
  induction h with
  | nil => exact ⟨[],0,[],0,.nil _,.nil _,add_zero _⟩
  | @step x z y l c i hx hz _ ih =>
    obtain ⟨k,u,m,v,hk,hm,eq⟩ := ih
    rcases a.side i with ⟨j,hj,h⟩ | ⟨j,hj,h⟩
    · have e : Route left dev (r x) (r z) [j] (dist (dev x) (dev z)) := by
        rw [(h x hx).1,(h z hz).1]
        exact .one j (hj hx) (hj hz)
      have e' : s x = s z := (h x hx).2.trans (h z hz).2.symm
      exact ⟨_,_,_,_,e.append hk,e'.symm ▸ hm,by rw [add_assoc,eq]⟩
    · have e : Route right dev (s x) (s z) [j] (dist (dev x) (dev z)) := by
        rw [(h x hx).1,(h z hz).1]
        exact .one j (hj hx) (hj hz)
      have e' : r x = r z := (h x hx).2.trans (h z hz).2.symm
      exact ⟨_,_,_,_,e'.symm ▸ hk,e.append hm,by rw [add_left_comm,eq]⟩

theorem Cut.pair (a : Cut face left right p r s) (h : Joined face dev x y) :
    Joined left dev (r x) (r y) ∧ Joined right dev (s x) (s y) ∧
      intrinsic left dev (r x) (r y) + intrinsic right dev (s x) (s y)
         ≤ intrinsic face dev x y := by
  obtain ⟨l,c,w⟩ := h
  obtain ⟨_,_,_,_,f,g,_⟩ := a.project w
  refine ⟨f.joined,g.joined,w.joined.lower ?_⟩
  intro k t q
  obtain ⟨_,_,_,_,f',g',eq⟩ := a.project q
  exact (add_le_add f'.bound g'.bound).trans_eq eq

theorem Cut.left_eq (a : Cut face left right p r s) (h : Joined face dev x y)
    (inc : ∀ i, ∃ j, left i ⊆ face j)
    (hx : r x = x) (hy : r y = y) :
    intrinsic left dev x y = intrinsic face dev x y := by
  obtain ⟨hl,hr,hs⟩ := a.pair h
  have hle := le_trans (le_add_of_nonneg_right hr.nonneg) hs
  rw [hx,hy] at hle hl
  exact le_antisymm hle (hl.enlarge inc).2

theorem Cut.network (a : Cut face left right p r s) (K : List (X × X))
    (valid : ∀ e ∈ K, Joined face dev e.1 e.2) :
    weight (intrinsic left dev) (push r K) + weight (intrinsic right dev) (push s K)
       ≤ weight (intrinsic face dev) K := by
  induction K with
  | nil => simp [push,weight]
  | cons e k ih =>
    have step := (a.pair (valid e (by simp))).2.2
    have tail := ih fun b hb => valid b (List.mem_cons_of_mem _ hb)
    simp only [push,weight,List.map_cons,List.sum_cons] at tail ⊢
    linarith

/-- A connected network between a left and a right mark yields connected
projected networks from those marks to the joint. -/
theorem Cut.cross_link {K : List (X × X)} (_a : Cut face left right p r s)
    (h : Linked K x y) (hx : r x = x ∧ s x = p) (hy : s y = y ∧ r y = p) :
    Linked (push r K) x p ∧ Linked (push s K) p y := by
  constructor
  · simpa only [hx.1,hy.2] using h.push r
  · simpa only [hx.2,hy.1] using h.push s

end Oct.Marked
