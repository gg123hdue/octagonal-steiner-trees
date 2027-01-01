import BridgeFixedCompletion
/-! On the selected network it suffices to exclude junctions on marks. Other minimizers are unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Marked
open Oct.Extremal (dev cost plain)
open scoped Classical
open Filter _root_.Topology
open Oct.Motion (Mesh)


variable {M J W : Type} [DecidableEq W] {T : Topology M J}
variable {A : Motion.Mesh W} {p : W → Site} {names : Option M ↪ W}
variable {lift : Node M J → A.Pt} {t : ℝ} {len : M ⊕ J → ℝ}
variable {x y z : A.Pt} {u : ℝ → A.Pt} {a b : ℝ} {e f : M ⊕ J}

open Collapse
open Oct.Arbor (anchors)

/-- The reverse implication to `Leaves.avoid` uses incidence only. -/
theorem leaves_of_disjoint {C : Type} [Fintype M] [Fintype J] {Z : Fibres M J C}
    (apart : ∀ j i, Z.free j ≠ Z.mark i) : Z.Leaves := by
  intro m
  have only (u : Z.Arm (Z.mark m)) : u.val = Z.markEdge m := by
    rcases u.property with ⟨a,_⟩|⟨a,_⟩
    · unfold Fibres.src at a
      cases e : Z.T.outgoing.symm u.val with
      | none =>
        rw [e] at a
        have same : none = m := Z.distinct a
        subst m
        rw [←Z.T.outgoing.apply_symm_apply u.val,e]
        rfl
      | some k =>
        rw [e] at a
        exact (apart k.1 m a).elim
    · cases e : u.val with
      | inl v =>
        rw [e] at a
        have same : some v = m := Z.distinct a
        subst m
        rfl
      | inr j =>
        rw [e] at a
        exact (apart j m a).elim
  rw [Fintype.card_le_one_iff]
  exact fun i j => Subtype.ext ((only i).trans (only j).symm)

structure Selected [Fintype M] [Fintype J] (T : Topology M J) (A : Motion.Mesh W)
    (p : W → Site) (names : Option M ↪ W) (lift : Node M J → A.Pt)
    (t : ℝ) (len : M ⊕ J → ℝ) : Prop extends Frozen T A names p t len lift where
  pos : Positive A.faces (dev p)
  level : 1 ≤ alpha * plain A.faces (anchors A names) p
  apart : ∀ j i, lift (joint j) ≠ lift (leaf i)

namespace Selected

variable [Fintype M] [Fintype J] [Finite W]
  (h : Selected T A p names lift t len)
include h

omit [Finite W] in
def fibres : Fibres M J A.Pt where
  T := T
  mark i := lift (leaf i)
  free j := lift (joint j)
  distinct := by
    intro i j e
    change lift (leaf i)=lift (leaf j) at e
    rw [h.toFixed.placed,h.toFixed.placed] at e
    apply names.injective
    exact A.at_inj e

omit [Finite W] in
theorem dst (e : M ⊕ J) : h.fibres.dst e = lift (some e) := by
  cases e <;> rfl

omit [Finite W] in
theorem src (e : M ⊕ J) : h.fibres.src e = lift (T.parent e) := by
  simp only [Collapse.Fibres.src,Motion.Tree.parent,fibres]
  cases T.outgoing.symm e <;> rfl

omit [Finite W] in
def drawing : Fibres.Drawing h.fibres t where
  length := len
  point := A.coords p
  nonneg := h.nonneg
  contracts e := by
    rw [h.src,h.dst,← h.distance]
    exact A.polygon.dist_zero h.pos _ _
  diff e := by
    rw [h.src,h.dst]
    exact h.toFixed.diff e

omit [Finite W] in
theorem arm_price (e : M ⊕ J) :
    A.oct p (h.fibres.src e) (h.fibres.dst e) = len e := by
  rw [h.src,h.dst,h.distance]

theorem arm_path (e : M ⊕ J) :
    ∃ u, Strand A p (h.fibres.src e) (h.fibres.dst e) u := by
  rw [h.src,h.dst]
  exact h.toFixed.visible h.pos e

omit [Finite W] in
theorem leaves : h.fibres.Leaves := leaves_of_disjoint h.apart

omit [Finite W] in
theorem nonmark (hz : Nonempty (h.fibres.Centres x)) (i : W) : x ≠ A.atLabel i := by
  obtain ⟨⟨j,hj⟩⟩ := hz
  rw [←hj]
  exact h.toFrozen.no_centres h.pos h.level h.apart j i

omit [Finite W] in
def bonds (i : M ⊕ J) := (h.fibres.src i,h.fibres.dst i)

omit [Finite W] in
theorem extract :
    Extract (A.oct p) ((anchors A names).image (asPoint A.faces)) h.bonds [] [] := by
  apply Extract.first
  have eq : h.bonds = Arbor.edge T lift := by
    funext i
    rw [bonds,h.src,h.dst]
    rfl
  rw [eq]
  exact h.toFrozen.cheapest h.level

omit [Finite W] in
theorem metric (x y : A.Pt) (ne : x ≠ y) : 0 < A.oct p x y :=
  ((A.polygon.travel _).nn _ _).lt_of_ne fun a => ne ((A.polygon.dist_zero h.pos _ _).mp a.symm)

omit [Finite W] in
def far (x : A.Pt) (e : h.fibres.Arm x) : A.Pt :=
  if h.fibres.src e.val=x then h.fibres.dst e.val else h.fibres.src e.val

omit [Finite W] in
theorem arm (e : h.fibres.Arm x) :
    Joins h.bonds e.val x (h.far x e) ∧ inc x (h.bonds e.val) ∧
      0 < len e.val ∧ A.oct p x (h.far x e) = len e.val := by
  rcases e.property with ⟨a,b⟩|⟨a,b⟩
  · have price : A.oct p x (h.far x e) = len e.val := by
      rw [far,ite_eq_left a]
      simpa only [a] using h.arm_price e.val
    exact ⟨.inl (by simp [bonds,far,a]),.inl a.symm,
      h.drawing.positive (e:=e.val) (fun he => b (he.symm.trans a)),price⟩
  · have price : A.oct p x (h.far x e) = len e.val := by
      rw [far,ite_eq_right b,A.oct_symm]
      simpa only [a] using h.arm_price e.val
    exact ⟨.inr (by simp [bonds,far,b,a]),.inr a.symm,
      h.drawing.positive (e:=e.val) (fun he => b (he.trans a)),price⟩

end Selected

end Oct.Bridge.Rooted
