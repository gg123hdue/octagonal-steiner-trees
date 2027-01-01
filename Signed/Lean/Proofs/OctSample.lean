import OctPaint
import MarkedPathEdge

/-! Smooth trivalent minimizers with a single indexed root, including
all edge incidences, their total cost and the balance condition. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Arbor
open Oct.Marked Oct.Motion Finset
open scoped Classical

open Oct.Extremal Filter Topology
variable {V M J : Type} [DecidableEq V] [Fintype M] [Fintype J]
    {T : Mesh V} {q : V → Vec} {a : Option M ↪ V}
    {hp : Positive T.faces (dev q)}
    {t : Skeleton M J} {n : ℕ} {p : Tree.Node M J → T.Pt}


def endsAt (a : Option M ↪ V) : Finset V := univ.image a
def anchors (T : Mesh V) (a : Option M ↪ V) := (endsAt a).image T.idx
def markedHome (T : Mesh V) (a : Option M ↪ V) : Option M ↪ Label T.faces :=
  ⟨T.idx ∘ a,fun _ _ h => a.injective (congrArg Subtype.val h)⟩

theorem home_eq (T : Mesh V) (a : Option M ↪ V) :
    univ.image (markedHome T a) = anchors T a := by
  rw [anchors,endsAt,image_image]
  rfl

def displacement (T : Mesh V) (q : V → Vec) (t : Skeleton M J)
    (p : Tree.Node M J → T.Pt) (e : M ⊕ J) : Vec :=
  T.coords q (p (some e)) - T.coords q (p (t.parent e))

structure Sample (T : Mesh V) (q : V → Vec) (hp : Positive T.faces (dev q))
    (a : Option M ↪ V) (n : ℕ) (t : Skeleton M J) (p : Tree.Node M J → T.Pt) : Prop where
  choose : ∃ K, SmoothNet (T.surface n q hp) (endsAt a) K ∧
    Ordered t K (T.atLabel ∘ a) p

namespace Sample

theorem exists_one (hp : Positive T.faces (dev q))
    (c : Fintype.card J=Fintype.card M-1) {K : List (T.Pt × T.Pt)}
    (h : SmoothNet (T.surface n q hp) (endsAt a) K) :
    ∃ (t : Skeleton M J) (p : Tree.Node M J → T.Pt), Sample T q hp a n t p := by
  have u : Names ((endsAt a).image T.atLabel) K (T.atLabel ∘ a) :=
    ⟨h.trivalent, T.at_inj.comp a.injective, by rw [endsAt,image_image]⟩
  obtain ⟨t,p,g⟩ := u.fix_count c
  exact ⟨t,p,⟨K,h,g⟩⟩

theorem marks (h : Sample T q hp a n t p) (i : Option M) : p (tip i)=T.atLabel (a i) := by
  obtain ⟨_,_,g⟩ := h.choose
  exact g.marks i

theorem cost_eq (h : Sample T q hp a n t p) :
    (∑ e, Smooth.G n (displacement T q t p e)) = smCost T.faces (anchors T a) q n := by
  obtain ⟨K,u,g⟩ := h.choose
  have eq (e) : Smooth.G n (displacement T q t p e) =
      (T.surface n q hp).d (p (t.parent e)) (p (some e)) :=
    ((T.surface n q hp).rev (u.straight (g.adj e))).trans ((T.surface n q hp).sym _ _)
  rw [Finset.sum_congr rfl (fun e _ => eq e),g.cost (T.surface n q hp).sym,u.opt.cost,
    smCost,cloud,anchors,image_image]
  rfl

theorem edge [Finite V] (h : Sample T q hp a n t p) (e : M ⊕ J) :
    ∃ γ, T.StraightEdge q (p (t.parent e)) (p (some e)) γ ∧
      Chord (T.surface n q hp) (p (t.parent e)) (p (some e)) γ := by
  obtain ⟨K,u,g⟩ := h.choose
  exact u.edge (g.adj e)

theorem stars (h : Sample T q hp a n t p) :
    t.Stars n (Select.normalize n ∘ displacement T q t p) := by
  obtain ⟨K,u,g⟩ := h.choose
  intro j
  let S := T.surface n q hp
  let y := p (some (.inr j))
  let v (i : Fin 3) := armVec S y (p (t.neighbour j i))
  have out : y ∉ (endsAt a).image S.label := by
    rw [endsAt,image_image]
    exact (fork_iff.mp (g.forks j)).2
  have inj := g.inj.comp (t.separate j)
  have star := u.star out (g.neighbour j 0) (g.neighbour j 1) (g.neighbour j 2)
    (inj.ne (by decide : (0 : Fin 3)≠1)) (inj.ne (by decide : (0 : Fin 3)≠2))
    (inj.ne (by decide : (1 : Fin 3)≠2))
  have b (k : Bool) := t.parent_child j k
  have d : -Select.normalize n (displacement T q t p (.inr j)) = Select.normalize n (v 0) := by
    change -Select.normalize n (T.coords q y - T.coords q (p (t.parent (.inr j)))) =
      Select.normalize n (T.coords q (p (t.parent (.inr j))) - T.coords q y)
    rw [←neg_sub (T.coords q y),Select.normalize,Select.normalize,Select.G_neg,smul_neg]
  change Select.Regular n ![-Select.normalize n (displacement T q t p (.inr j)),
    Select.normalize n (displacement T q t p (t.child j false)),
    Select.normalize n (displacement T q t p (t.child j true))]
  rw [d,displacement,displacement,b,b]
  exact ⟨_,_,_,star⟩

end Sample
end Oct.Arbor
