import BridgeIncidence
/-! Signed codes on contracted stars. Local fixed-end minimality is only used to compare explicit moving rods. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Collapse
open Oct.Lattice
open Oct.Motion (Colour ray)

open Classical
namespace Fibres
variable {M J C : Type} (Z : Fibres M J C)
def forward (e : M ⊕ J) : Bool := decide (Z.T.sgn e=1)

theorem forward_value (e : M ⊕ J) : Z.T.sgn e=if Z.forward e then 1 else -1 := by
  simp only [forward,decide_eq_true_eq]
  split
  next h => exact h
  next h =>
    have q := Z.T.unit e
    have u : (Z.T.sgn e-1)*(Z.T.sgn e+1)=0 := by linarith
    have z := (mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr h)
    linarith

theorem change (j : J) (b : Bool) :
    Z.forward (Z.T.child j b)= !Z.forward (.inr j) := by
  have eq : Z.T.sgn (Z.T.child j b)= -Z.T.sgn (.inr j) := Z.T.flip _ _
  rw [Z.forward_value,Z.forward_value] at eq
  cases h : Z.forward (Z.T.child j b) <;> cases k : Z.forward (.inr j) <;>
      first | rfl | norm_num [h,k] at eq

def code (c : C) (e : Z.Arm c) : Code :=
  (if Z.src e.val=c then Z.forward e.val else !Z.forward e.val,Z.T.colour e.val)
def starAt (c : C) : Set Code := Set.range (Z.code c)

theorem ends_sign {e : M ⊕ J} (h : Z.src e≠Z.dst e) :
    (Z.forward e,Z.T.colour e)∈Z.starAt (Z.src e) ∧
      reverse (Z.forward e,Z.T.colour e)∈Z.starAt (Z.dst e) := by
  constructor
  · exact ⟨⟨e,.inl ⟨rfl,h.symm⟩⟩,by simp [code]⟩
  · exact ⟨⟨e,.inr ⟨rfl,h⟩⟩,by simp [code,h,reverse]⟩

variable [Fintype M] [Fintype J] {Z} {c : C} {t : ℝ}

theorem same_sign (h : Z.Leaves) {j : J} (f : Z.free j=c)
    (lone : Fintype.card (Z.Centres c)≤1) (e : Z.Arm c) :
    (Z.code c e).1 = !Z.forward (.inr j) := by
  have uniq (k : J) (hk : Z.free k=c) : k=j :=
    congrArg Subtype.val ((Fintype.card_le_one_iff.mp lone) ⟨k,hk⟩ ⟨j,f⟩)
  obtain ⟨e,q⟩ := e
  rcases q with ⟨p,v⟩|⟨p,v⟩
  · simp only [code,ite_eq_left p]
    unfold src at p
    cases eq : Z.T.outgoing.symm e with
    | none =>
      rw [eq] at p
      exact False.elim (h.avoid none j (f.trans p.symm))
    | some pair =>
      obtain ⟨k,b⟩ := pair
      rw [eq] at p
      have uk := uniq k p
      subst k
      have q : e=Z.T.child j b := by
        rw [←Z.T.outgoing.apply_symm_apply e,eq]
      rw [q,Z.change]
  · simp only [code,ite_eq_right v]
    cases e with
    | inl m => exact False.elim (h.avoid (some m) j (f.trans p.symm))
    | inr k => rw [uniq k p]

theorem triad (h : Z.Leaves) (z : Nonempty (Z.Centres c))
    (lone : Fintype.card (Z.Centres c)≤1)
    (localStar : Star t (Z.code c)) :
    Triad (Z.starAt c) := by
  have p := h.degree z
  have pos := Fintype.card_pos_iff.mpr z
  obtain ⟨⟨j,f⟩⟩ := z
  have sign := same_sign h f lone
  let g : Z.Arm c → Colour := fun e => (Z.code c e).2
  have inj : Function.Injective g :=
    fun e a eq => localStar.injective (Prod.ext ((sign e).trans (sign a).symm) eq)
  have card := Fintype.card_le_of_injective g inj
  have eq : Fintype.card (Z.Arm c) = Fintype.card Colour := by
    simp only [Colour,Fintype.card_fin] at card ⊢
    omega
  have sur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,eq⟩).2
  refine ⟨!Z.forward (.inr j),?_⟩
  intro w
  constructor
  · rintro ⟨e,rfl⟩
    exact sign e
  · intro u
    obtain ⟨e,he⟩ := sur w.2
    exact ⟨e,Prod.ext ((sign e).trans u.symm) he⟩

/-- Fixed-terminal local minimality on each star and adjacent pair.
No direction exclusions are assumed. -/
structure Minimal (Z : Fibres M J C) (t : ℝ) : Prop where
  leaves : Z.Leaves
  charts : ∀ c, Nonempty (Z.Centres c) → Nonempty (Star t (Z.code c))
  patches : ∀ c z, c≠z → Nonempty (Z.Centres c) → Nonempty (Z.Centres z) →
    ∀ (e : M ⊕ J), (Z.src e=c ∧ Z.dst e=z) ∨ (Z.dst e=c ∧ Z.src e=z) →
      Neighbour t (Z.starAt c) (Z.starAt z)
        (if Z.src e=c then (Z.forward e,Z.T.colour e) else reverse (Z.forward e,Z.T.colour e))

theorem Minimal.kinds (h : Z.Minimal t) (z : Nonempty (Z.Centres c)) :
    Kind t (Z.starAt c) := by
  obtain ⟨q⟩ := h.charts c z
  by_cases lone : Fintype.card (Z.Centres c)≤1
  · exact .inl (triad h.leaves z lone q)
  · have n := h.leaves.degree z
    exact .inr (q.quad (by omega))

theorem Minimal.collapse (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c)) :
    Fintype.card (Z.Centres c)=2 ∧ Fintype.card (Z.Arm c)=4 ∧ Quad t (Z.starAt c) := by
  have z : Nonempty (Z.Centres c) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨q⟩ := h.charts c z
  have n := h.leaves.degree z
  have lower : 4≤Fintype.card (Z.Arm c) := by omega
  have e := (q.classify lower).1
  exact ⟨by omega,e,q.quad lower⟩
end Fibres

namespace Fibres
variable {M J C : Type} [Fintype M] [Fintype J] {Z : Fibres M J C}
variable {c : C} {t : ℝ}

theorem Minimal.isolated (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c))
    (e : M ⊕ J) (p : Nonempty (Z.Centres (Z.src e))) (q : Nonempty (Z.Centres (Z.dst e))) :
    Z.src e=c ↔ Z.dst e=c := by
  have cross := (h.collapse crowded).2.2
  by_cases same : Z.src e=Z.dst e
  · rw [same]
  obtain ⟨left,right⟩ := Z.ends_sign same
  constructor
  · intro eq
    rw [←eq] at cross
    have adj := h.patches _ _ same p q e (.inl ⟨rfl,rfl⟩)
    rw [ite_eq_left rfl] at adj
    exact False.elim (no_neighbour cross (h.kinds q) left right adj)
  · intro eq
    rw [←eq] at cross
    have adj := h.patches _ _ (Ne.symm same) q p e (.inr ⟨rfl,rfl⟩)
    rw [ite_eq_right same] at adj
    have sign : reverse (reverse (Z.forward e,Z.T.colour e))∈Z.starAt (Z.src e) := by
      simpa [reverse] using left
    exact False.elim (no_neighbour cross (h.kinds p) right sign adj)

theorem Minimal.traceRoot (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c))
    (j : J) : Z.free j=c ↔ Z.dst (Z.T.outgoing none)=c := by
  cases g : Z.T.outgoing.symm (.inr j) with
  | none =>
    have eq : Z.T.outgoing none=.inr j := by rw [←g,Equiv.apply_symm_apply]
    rw [eq]
    rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    have src' : Z.src (.inr j) = Z.free a := by rw [src,g]
    have p : Nonempty (Z.Centres (Z.src (.inr j))) :=
      ⟨⟨a,src'.symm⟩⟩
    have q : Nonempty (Z.Centres (Z.dst (.inr j))) := ⟨⟨j,rfl⟩⟩
    have cur := h.isolated crowded (.inr j) p q
    rw [src'] at cur
    exact cur.symm.trans (h.traceRoot crowded a)
termination_by Z.T.depth (.inr j)
decreasing_by exact Z.T.parent_lt g

theorem Minimal.all_at (h : Z.Minimal t) (crowded : 2≤Fintype.card (Z.Centres c)) :
    (∀ j, Z.free j=c) ∧ Fintype.card J=2 ∧ Fintype.card (Option M)=4 ∧ Quad t (Z.starAt c) := by
  obtain ⟨⟨j,e⟩⟩ : Nonempty (Z.Centres c) := Fintype.card_pos_iff.mp (by omega)
  have p := (h.traceRoot crowded j).mp e
  have all (i : J) : Z.free i=c := (h.traceRoot crowded i).mpr p
  obtain ⟨centres,_,cross⟩ := h.collapse crowded
  let f : J → Z.Centres c := fun i => ⟨i,all i⟩
  have inj : Function.Injective f := fun i j w => congrArg Subtype.val w
  have sur : Function.Surjective f := fun b => ⟨b.val,rfl⟩
  have num : Fintype.card J=2 :=
    (Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).trans centres
  have count := Z.T.edge_count
  rw [Fintype.card_sum] at count
  exact ⟨all,num,by rw [Fintype.card_option];omega,cross⟩
end Fibres

end Oct.Bridge.Collapse
