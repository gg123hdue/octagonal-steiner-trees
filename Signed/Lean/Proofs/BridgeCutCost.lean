import BridgeCutPivot
/-! Internal and outgoing charges of a branch, in the original pseudometric array. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

theorem Across.connects {X : Type} {K : List (X × X)} {f : Node M J → X}
    (b : Across T e x y) (paid : Linked K (f (T.parent e)) (f (some e))) :
    Linked K (f x) (f y) := by
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact paid.symm
  · exact paid

theorem Track.reaches {X : Type} {K : List (X × X)} {f : Node M J → X}
    (b : Track T τ x u)
    (paid : ∀ e ∈ u.edges, Linked K (f (T.parent e)) (f (some e))) (a : m ∈ u.marks) :
    Linked K (f u.root) (f (leaf m)) := by
  induction b with
  | @tip e i _ _ =>
    have eq : m = i := List.mem_singleton.mp a
    subst i
    exact Linked.self _ _
  | @fork e j l r _ _ _ left right ih ig =>
    simp only [Limb.edges,List.mem_cons,List.mem_append] at paid
    rcases List.mem_append.mp a with hm|hm
    · exact (left.link.rev.connects (paid _ (.inl rfl))).trans
        (ih (fun e h => paid e (.inr (.inr (.inl h)))) hm)
    · exact (right.link.rev.connects (paid _ (.inr (.inl rfl)))).trans
        (ig (fun e h => paid e (.inr (.inr (.inr h)))) hm)

open Finset

def Limb.owners (u : Limb M J) : Finset (Option M) := u.marks.toFinset
def Limb.inside (u : Limb M J) (l : M ⊕ J → ℝ) := (u.edges.map l).sum
def Limb.toll (u : Limb M J) (l : M ⊕ J → ℝ) := l u.key + u.inside l

@[simp] theorem Limb.in_owners : m ∈ u.owners ↔ m ∈ u.marks := List.mem_toFinset

@[simp] theorem Limb.fork_owners :
    (Limb.fork e j u v).owners = u.owners ∪ v.owners := by
  ext
  simp [Limb.marks]

@[simp] theorem Limb.fork_inside :
    (Limb.fork e j u v).inside l = u.toll l + v.toll l := by
  simp only [Limb.toll,Limb.inside,Limb.edges,List.map_cons,List.sum_cons,
    List.map_append,List.sum_append]
  ring

def cutPrice (A : Motion.Mesh V) (p : V → XY) (a : Option M ↪ V) (S : Finset (Option M)) :=
  alpha * plain A.faces (S.image (A.idx ∘ a)) p

def between (A : Motion.Mesh V) (p : V → XY) (a : Option M ↪ V) (i k : Option M) :=
  MST.bottle (labelDist A.faces (dev p)) (A.idx (a i)) (A.idx (a k))

variable {S R : Finset (Option M)}

theorem cutPrice_subadd (i : m ∈ S) (j : m ∈ R) :
    cutPrice A p a (S ∪ R) ≤ cutPrice A p a S + cutPrice A p a R := by
  rw [cutPrice,cutPrice,cutPrice,image_union,←mul_add]
  exact mul_le_mul_of_nonneg_left (MST.split_le (plain_ultra A.polygon p)
    (mem_image_of_mem _ i) (mem_image_of_mem _ j)) alpha_pos.le

theorem cutPrice_cross (i : m ∈ S) (j : m ∈ R)
    (tight : cutPrice A p a (S ∪ R) = cutPrice A p a S + cutPrice A p a R)
    {c d : Option M} (hc : c ∈ S) (hd : d ∈ R) :
    between A p a c d = max (between A p a c m) (between A p a m d) := by
  rw [cutPrice,cutPrice,cutPrice,image_union,←mul_add] at tight
  have eq := mul_left_cancel₀ alpha_pos.ne' tight
  have corners := MST.split_necessity (plain_ultra A.polygon p)
    (mem_image_of_mem (A.idx ∘ a) i) (mem_image_of_mem (A.idx ∘ a) j) eq
    (mem_image_of_mem (A.idx ∘ a) hc) (mem_image_of_mem (A.idx ∘ a) hd)
  exact corners

variable [Fintype M] [Fintype J]

theorem Glued.partition (b : Glued T τ u v) : u.owners ∪ v.owners = univ := by
  apply eq_univ_of_forall
  intro i
  simpa only [mem_union,Limb.in_owners,← List.mem_append] using
    b.marks.mem_iff.mpr (mem_toList.mpr (mem_univ i))

theorem Glued.bills (b : Glued T τ u v) :
    u.toll l + v.inside l = ∑ e, l e := by
  have q := (b.edges.map l).sum_eq
  simp only [Limb.full,Limb.all,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at q
  simpa [Limb.toll,Limb.inside] using q

theorem Frozen.cutPrice_all (h : Frozen T A a p t l g)
    (level : 1 ≤ alpha * plain A.faces (anchors A a) p) : cutPrice A p a univ = 1 := by
  simpa only [cutPrice,Oct.Arbor.anchors,Oct.Arbor.endsAt,image_image] using (h.equality level).2

theorem Frozen.linked_upper (h : Frozen T A a p t l g)
    {K : List (A.Pt × A.Pt)} {x : A.Pt}
    (reach : ∀ i ∈ S, Linked K x (g (leaf i))) :
    cutPrice A p a S ≤ weight (A.oct p) K := by
  refine (Oct.marked_disk A.polygon h.valid _).trans ?_
  apply steiner_le (A.polygon.travel (dev p))
  have near : ∀ y ∈ (S.image (A.idx ∘ a)).image (asPoint A.faces), Linked K x y := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have eq : g (leaf i) = asPoint A.faces ((A.idx ∘ a) i) := h.toFixed.placed i
    rw [←eq]
    exact reach i hi
  exact fun y hy z hz => (near y hy).symm.trans (near z hz)

theorem Frozen.wire_bill (h : Frozen T A a p t l g) (u : Limb M J) :
    weight (A.oct p) (u.edges.map (Arbor.edge T g)) = u.inside l := by
  simp only [weight,List.map_map,Function.comp_def,Arbor.edge,h.distance,Limb.inside]

omit [Fintype M] [Fintype J] in
theorem Track.wire_reaches (b : Track T τ x u) (g : Node M J → A.Pt)
    (hm : m ∈ u.owners) :
    Linked (u.edges.map (Arbor.edge T g)) (g u.root) (g (leaf m)) :=
  b.reaches (fun e he => linked_edge (List.mem_map.mpr ⟨e,he,rfl⟩)) (Limb.in_owners.mp hm)

theorem Frozen.internal (h : Frozen T A a p t l g) (b : Track T τ x u) :
    cutPrice A p a u.owners ≤ u.inside l :=
  (h.linked_upper fun _ hm => b.wire_reaches g hm).trans_eq (h.wire_bill u)

theorem Frozen.outward (h : Frozen T A a p t l g) (b : Track T τ x u) (m : Option M) :
    cutPrice A p a (insert m u.owners) ≤ A.oct p (g u.root) (g (leaf m)) + u.inside l := by
  let K := (g u.root,g (leaf m))::(u.edges.map (Arbor.edge T g))
  have con : ∀ i ∈ insert m u.owners, Linked K (g u.root) (g (leaf i)) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact linked_edge List.mem_cons_self
    exact (b.wire_reaches g hi).mono (fun _ hk => List.mem_cons_of_mem _ hk)
  apply (h.linked_upper con).trans_eq
  unfold K
  rw [weight_cons,h.wire_bill]

end Oct.Bridge.Rooted
