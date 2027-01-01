import BridgeRadii
/-! Contraction closure with auxiliary labels retained in bottleneck chains. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

open Oct.MST

variable {ι β : Type} [Fintype ι] [DecidableEq β]
    {t : ℝ} {p : ι → V} {l : ι → ℝ} {d : β → β → ℝ}

theorem Cross.auxiliary (K : Cross t p l) (f : ι → β)
    (sym : ∀ i j,d i j=d j i)
    (axial : ∀ i j,d (f i) (f j)≤l i+l j)
    (radial : ∀ i j,dot (p i-K.centre) (p j-K.centre)=0 →
      Radial d (f i) (f j) (l i) (l j) (N (p i-p j))) :
    (4-r)*mass (bottle d) (Finset.univ.image f)≤3*∑ i,l i ∧
      Oct.alpha*mass (bottle d) (Finset.univ.image f)<∑ i,l i := by
  classical
  obtain ⟨X,A,B,C,h1,h2,h3,ax,bx,ca,_,eq,sum⟩ := K.ordered
  have side {i j : ι} (h : (K.index i).2≠(K.index j).2) :
      Radial d (f i) (f j) (l i) (l j) (adjacentLength (l i) (l j)) := by
    obtain ⟨v,w⟩ := K.relation h
    rw [←w]
    exact radial i j v
  have price := radial_cross sym (K.pos X) h1 h2 h3 (side ax) (side bx)
    (by rw [sym (f C) (f X)];exact axial X C) (side ca)
  rw [sum,eq,Finset.image_insert,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
  exact ⟨price.sharp,price.strict⟩

namespace Fibres
open Classical
variable {M J C : Type} [Fintype M] [Fintype J]
    {Z : Fibres M J C}
structure Access (P : Drawing Z t) (d : β → β → ℝ) (f : Option M → β) : Prop where
  sym : ∀ i j,d i j=d j i
  direct : ∀ c, 2≤Fintype.card (Z.Centres c) →
    ∀ i j,d (f i) (f j)≤P.radius i+P.radius j
  sector : ∀ c, 2≤Fintype.card (Z.Centres c) →
    ∀ i j, dot (P.tip i-P.point c) (P.tip j-P.point c)=0 →
    Radial d (f i) (f j) (P.radius i) (P.radius j) (N (P.tip i-P.tip j))

theorem Drawing.dichotomy_cost (P : Drawing Z t) (h : Z.Minimal t) {f : Option M → β}
    (reach : Access P d f) :
    (Function.Injective Z.free ∧ ∀ e,0<P.length e) ∨
    (Fintype.card (Option M)=4 ∧ Fintype.card J=2 ∧
     Nonempty (Cross t P.tip P.radius) ∧
     (4-r)*mass (bottle d) (Finset.univ.image f)≤3*∑ e,P.length e ∧
     Oct.alpha*mass (bottle d) (Finset.univ.image f)<∑ e,P.length e) := by
  by_cases small : ∀ c,Fintype.card (Z.Centres c)≤1
  · obtain ⟨inj,arms⟩ := h.uncollapsed small
    exact .inl ⟨inj,fun e => P.positive (arms e)⟩
  obtain ⟨c,large⟩ := not_forall.mp small
  have crowded : 2≤Fintype.card (Z.Centres c) := by omega
  obtain ⟨_,nj,nm,_⟩ := h.all_at crowded
  obtain ⟨K,centre⟩ := P.centred h crowded
  refine .inr ⟨nm,nj,⟨K⟩,?_⟩
  rw [P.bare_cost h crowded]
  apply K.auxiliary f reach.sym (reach.direct c crowded)
  rw [centre]
  exact reach.sector c crowded

theorem Drawing.all_positive (P : Drawing Z t) (h : Z.Minimal t) {f : Option M → β}
    (reach : Access P d f)
    (budget : (∑ e,P.length e) ≤ Oct.alpha*mass (bottle d) (Finset.univ.image f)) :
    Function.Injective Z.free ∧ ∀ e,0<P.length e := by
  rcases P.dichotomy_cost h reach with left|⟨_,_,_,_,hi⟩
  · exact left
  · exact False.elim (not_le.mpr hi budget)
end Fibres

end Oct.Bridge.Collapse
