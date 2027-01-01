import OctFineDistances
import OctFineSpend
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.GridProof.Fine
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model Oct.Switch
variable {i j v w : Grid} {C U : Finset Grid}



open Metric


theorem budget {L : ℝ} {m : ℕ} {S : Finset Grid}
    (cap : L*((27+12*r)/14) < m) (net : Patch C S P)
    (few : (C.card:ℝ) ≤ 1+L*((27+12*r)/28)) : P.length ≤ m := by
  have s := net.size
  have e : 2*(C.card:ℝ) < (m:ℝ)+2 := by linarith only [few,cap]
  have g : 2*C.card < m+2 := by exact_mod_cast e
  omega

theorem exact_budget {L : ℝ} {m : ℕ} (hm : 1≤m) (hl : 0<L)
    (cap : L*((27+12*r)/14)<m) (hd : 0<D) :
    ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block),
      Layout s A P ∧ Layout t B Q ∧ P.length = m ∧ Q.length = m ∧
      hausdorffDist (ink P) (ink Q) ≤ 5+u/2+2*D ∧
      L*((3*r-2)/4)-9/2-2*D ≤ hausdorffDist (↑s : Set Plane) (↑t : Set Plane) := by
  obtain ⟨v,cost⟩ := spending hl
  let a := fineBlock L hl v
  have p := Layout.one a
  obtain ⟨C,⟨S,Q,net,active⟩,limit,reach⟩ := illustrated a
  obtain ⟨⟨B,q⟩,unit⟩ := net.plan.packet
  have slots := budget cap net (limit.trans (by gcongr))
  have sheet : Layout (S.image (capPoint 1)) B Q := by rw [unit_marks];exact q
  obtain ⟨s',A',P',p',sz,pad⟩ := pad_one a hd hm
  obtain ⟨t',B',Q',q',tz,add⟩ := pad_to one_pos hd sheet unit slots
  rw [unit_marks] at add
  refine ⟨_,_,_,_,_,_,p',q',sz,tz,?_,?_⟩
  · have dl := pad.drawing_error hd
    have dr := add.drawing_error hd
    rw [hausdorffDist_comm] at dl dr
    exact (error_sum (compact p').2.1.nonempty (compact q').2.1.nonempty
      (compact p').1.isBounded (compact q').1.isBounded (compact p).2.1.nonempty (compact q).2.1.nonempty
      (compact p).1.isBounded (compact q).1.isBounded dl dr).trans
      (add_le_add_left (network net reach active) _)
  have hm := marks net reach
  change L*((3*r-2)/4)-9/2 ≤ _ at hm
  have live {s A P} (h : Layout s A P) : (↑s : Set Plane).Nonempty :=
    Finset.coe_nonempty.mpr (card_pos.mp (by obtain ⟨_,c⟩ := h.size;omega))
  have d := error_sum (live p) (live q) a.sites.finite_toSet.isBounded
    (S.image Switch.pt).finite_toSet.isBounded (live p') (live q')
    s'.finite_toSet.isBounded t'.finite_toSet.isBounded (pad.site_error hd) (add.site_error hd)
  linarith only [hm,d]


end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.exact_budget
