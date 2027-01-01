import BridgeFixedEquality
/-! Equality on the selected tree. A different minimizing network is allowed to split. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice Oct.Marked Oct.Smooth
open Oct.Motion (XY)
open Oct.Extremal (dev cost)
open scoped Classical
open Filter _root_.Topology

variable {M J V : Type} [DecidableEq V]
variable {A : Motion.Tree M J} {T : Motion.Mesh V} {a : Option M ↪ V}
variable {p : V → XY} {s : ℝ} {l : M ⊕ J → ℝ} {lift : Node M J → T.Pt}

open Oct.Extremal (plain)
open Oct.Arbor (anchors markedHome chosen home_eq)
open Finset
variable [Fintype M] [Fintype J]

omit [Fintype J] in
theorem Fixed.pin (h : Fixed A T a p s l lift) {x : T.Pt}
    (hx : x ∈ (anchors T a).image (asPoint T.faces)) : ∃ i, lift (leaf i) = x := by
  rw [←home_eq] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  exact ⟨b,h.placed b⟩

theorem Frozen.cheapest (h : Frozen A T a p s l lift)
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p) :
    Least (T.oct p) ((anchors T a).image (asPoint T.faces)) (A.net lift) := by
  refine ⟨T.polygon.travel _,?_,h.bill.le.trans (h.equality level).1.ge⟩
  intro x hx y hy
  obtain ⟨i,rfl⟩ := h.toFixed.pin hx
  obtain ⟨j,rfl⟩ := h.toFixed.pin hy
  exact (A.connected lift _).symm.trans (A.connected lift _)

omit [Fintype J] in
theorem anchor_nonempty (T : Motion.Mesh V) (a : Option M ↪ V) : (anchors T a).Nonempty :=
  ⟨T.idx (a none),mem_image_of_mem _ (mem_image_of_mem _ (mem_univ none))⟩

theorem Frozen.hit (h : Frozen A T a p s l lift) (pos : Positive T.faces (dev p))
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p) {i : V}
    {K : List (T.Pt × T.Pt)} (budget : weight (T.oct p) K ≤ 1)
    (reach : ∀ v, Linked K (T.atLabel i) (lift v)) : T.idx i ∈ anchors T a := by
  by_contra out
  have gain := fixed_auxiliary pos (anchor_nonempty T a) out
  have impossible := (level.trans_lt (mul_lt_mul_of_pos_left gain alpha_pos)).trans_le
    (Oct.marked_disk T.polygon h.valid _)
  refine impossible.not_ge ((steiner_le (T.polygon.travel (dev p)) ?_).trans budget)
  have chain (x) (hx : x ∈ (insert (T.idx i) (anchors T a)).image (asPoint T.faces)) :
      Linked K (T.atLabel i) x := by
    rw [image_insert] at hx
    rcases mem_insert.mp hx with rfl|hx
    · exact Linked.self _ _
    obtain ⟨j,rfl⟩ := h.toFixed.pin hx
    exact reach _
  exact fun x hx y hy => (chain x hx).symm.trans (chain y hy)

theorem Frozen.node_hit (h : Frozen A T a p s l lift) (pos : Positive T.faces (dev p))
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p)
    {i : V} {v : Node M J} (eq : T.atLabel i = lift v) : T.idx i ∈ anchors T a := by
  apply h.hit pos level h.bill.le
  intro w
  rw [eq]
  exact (A.connected lift _).symm.trans (A.connected lift _)

theorem Frozen.edge_hit (h : Frozen A T a p s l lift) (pos : Positive T.faces (dev p))
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p)
    {i : V} {e : M ⊕ J}
    (on : T.oct p (lift (A.parent e)) (T.atLabel i) + T.oct p (T.atLabel i) (lift (some e)) ≤
      T.oct p (lift (A.parent e)) (lift (some e))) : T.idx i ∈ anchors T a := by
  let x := lift (A.parent e)
  let y := lift (some e)
  let u := T.atLabel i
  let k := (A.net lift).erase (x,y)
  have perm : (A.net lift).Perm ((x,y)::k) :=
    List.perm_cons_erase (List.mem_map.mpr ⟨e,by simp,rfl⟩)
  let Q := (x,u)::(u,y)::k
  have least := ((h.cheapest level).perm perm).subdivide (z:=u) on
  have amount : weight (T.oct p) Q ≤ 1 := least.minimum.trans h.cost_le
  apply h.hit pos level amount
  intro v
  have link : Linked (A.net lift) x (lift v) :=
    (A.connected lift (A.parent e)).symm.trans (A.connected lift v)
  have xu : Linked Q x u := linked_edge List.mem_cons_self
  apply xu.symm.trans
  intro P hp
  apply link P
  intro f hf
  rcases List.mem_cons.mp (perm.mem_iff.mp hf) with rfl|ht
  · exact (xu P hp).trans (hp _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))

/-- Only the actual tree matters for excluding a passing contact.
A marked contact closes a circuit and a free one increases the price. -/
theorem Frozen.clean_rods (h : Frozen A T a p s l lift) (pos : Positive T.faces (dev p))
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p) : CleanRods A T p lift := by
  intro e i
  by_cases m : T.atLabel i = lift (A.parent e)
  · exact .inl m
  by_cases n : T.atLabel i = lift (some e)
  · exact .inr (.inl n)
  right;right
  by_contra! on
  have hit := h.edge_hit pos level on
  have sep (x y : T.Pt) (ne : x ≠ y) : 0 < T.oct p x y :=
    ((T.polygon.travel _).nn x y).lt_of_ne fun eq =>
      ne ((T.polygon.dist_zero pos _ _).mp eq.symm)
  have left := sep _ _ (Ne.symm m)
  have right := sep _ _ n
  have link : (lift (A.parent e),lift (some e)) ∈ A.net lift :=
    List.mem_map.mpr ⟨e,by simp,rfl⟩
  have mark : T.atLabel i ∈ (anchors T a).image (asPoint T.faces) := mem_image_of_mem _ hit
  exact (h.cheapest level).no_mark link mark
    (lt_of_lt_of_le (lt_add_of_pos_right _ right) on)
    (lt_of_lt_of_le (lt_add_of_pos_left _ left) on)

theorem Frozen.no_centres (h : Frozen A T a p s l lift) (pos : Positive T.faces (dev p))
    (level : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (marked : ∀ j i, lift (joint j) ≠ lift (leaf i)) :
    ∀ j i, lift (joint j) ≠ T.atLabel i := by
  intro j i eq
  have pin := h.node_hit pos level eq.symm
  obtain ⟨b,hb⟩ := h.toFixed.pin (mem_image_of_mem _ pin)
  exact marked j b (eq.trans hb.symm)

end Oct.Bridge.Rooted
