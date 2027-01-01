import OctFillWedge

/-! Passage from the exact budget to every smaller pad-compatible pair.
The coefficient can be used unchanged, since the auxiliary scale is free. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Fill
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.GridProof Oct.Proximity Oct.Model Oct.Switch

variable {F : V → V} {C U : Finset Grid} {i j : Grid}

open Metric

def Fixed (m : ℕ) (K : ℝ) : Prop :=
  ∀ {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block},
    Layout s A P → Layout t B Q → P.length=m → Q.length=m →
      hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q)

def Fillable (s : Finset Plane) (P : List Block) (m : ℕ) : Prop :=
  ∀ D : ℝ, 0<D → ∃ s' B R, Layout s' B R ∧ R.length=m ∧ Padding s s' P R D

theorem fillable {m : ℕ} (p : Layout s A P) (slots : P.length ≤ m) (h : Outlet s ∨ P.length=m) :
    Fillable s P m := by
  intro D hd
  rcases h with h|h
  · exact fill_to p h hd slots
  exact ⟨_,_,_,p,h,Subset.rfl,Set.Subset.rfl,
    fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩,fun x hx => ⟨x,hx,by rw [dist_self];exact hd.le⟩⟩

theorem transfer {m : ℕ} {K : ℝ} (nn : 0≤K) (valid : Fixed m K) (p : Layout s A P)
    (q : Layout t B Q) (hs : Fillable s P m) (ht : Fillable t Q m) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q) := by
  have step (D : ℝ) (hd : 0<D) : hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤
      K * (hausdorffDist (ink P) (ink Q)+2*D) + 2*D := by
    obtain ⟨s',A',P',p',sz,pad⟩ := hs D hd
    obtain ⟨t',B',Q',q',tz,add⟩ := ht D hd
    have dh := pad.drawing_error hd
    have dq := add.drawing_error hd
    rw [hausdorffDist_comm] at dh dq
    have via := error_sum (compact p').2.1.nonempty (compact q').2.1.nonempty
      (compact p').1.isBounded (compact q').1.isBounded (compact p).2.1.nonempty (compact q).2.1.nonempty
      (compact p).1.isBounded (compact q).1.isBounded dh dq
    have alive {s A P} (p : Layout s A P) : (↑s : Set Plane).Nonempty :=
      Finset.coe_nonempty.mpr (card_pos.mp (by obtain ⟨_,c⟩ := p.size;omega))
    have lower := error_sum (alive p) (alive q) s.finite_toSet.isBounded
      t.finite_toSet.isBounded (alive p') (alive q')
      s'.finite_toSet.isBounded t'.finite_toSet.isBounded (pad.site_error hd) (add.site_error hd)
    exact lower.trans (add_le_add_left ((valid p' q' sz tz).trans (mul_le_mul_of_nonneg_left via nn)) _)
  by_contra! bad
  let d := hausdorffDist (↑s : Set Plane) (↑t : Set Plane)-K*hausdorffDist (ink P) (ink Q)
  have hz : 0 < d := sub_pos.mpr bad
  have cost : 0 < 4*(K+1) := by positivity
  let e := d/(4*(K+1))
  have h := step e (div_pos hz cost)
  have one : 4*(K+1)*e = d := mul_div_cancel₀ _ cost.ne'
  unfold d at one hz
  linarith only [one,h,hz]

theorem transfer_tip {m : ℕ} {K : ℝ} (nn : 0≤K) (valid : Fixed m K) (p : Layout s A P)
    (q : Layout t B Q) (slots : P.length ≤ m) (slots' : Q.length ≤ m)
    (hs : Outlet s ∨ P.length=m) (ht : Outlet t ∨ Q.length=m) :
    hausdorffDist (↑s : Set Plane) (↑t : Set Plane) ≤ K * hausdorffDist (ink P) (ink Q) :=
  transfer nn valid p q (fillable p slots hs) (fillable q slots' ht)

end Oct.Fill
#print axioms Oct.Fill.transfer_tip
#print axioms Oct.Fill.transfer
