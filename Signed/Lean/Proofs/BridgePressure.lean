import BridgeTwigs
import BridgeLay
/-! A literal Oct.Pressure.Pure structure for the original signed Motion.Tree. No pressures or force parameters are supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)

variable {M J I : Type} {T : Topology M J}
variable {e : M ⊕ J} {x y : Node M J}

theorem ray_zero (c : Colour) : ray 0 c=pureRay c := by
  fin_cases c <;> norm_num [ray,pureRay]

def address (home : Option M ≃ I) (i : I) : Node M J := leaf (home.symm i)
theorem address_injective (home : Option M ≃ I) : Function.Injective (address (J:=J) home) :=
  leaf_injective.comp home.symm.injective

namespace Pose
variable (P : Pose T)

/-- The common chart before its final possible reflection. -/
def world (O : V) (x : Node M J) : V :=
  O + rectify T P.pivot P.t false (T.nodePoint P.t P.len x)

def tone := palette P.t false

theorem field (O : V) (h : Across T e x y) :
    P.world O y - P.world O x =
      P.len e • signed (P.sign x) (pureRay (P.tone (T.colour e))) := by
  rw [world,world,add_sub_add_left_eq_sub,←(rectify_move T P.pivot P.t false).sub,
     h.vector,rectify,standard_smul,Rooted.pure _ _ P.mode,smul_smul,←mul_assoc,sign_value,
     ray_zero,sign,tone]
  cases Rooted.positive T P.pivot x <;> simp [signed]

theorem measured (O : V) (e : M ⊕ J) :
    N ((arms T).diff (P.world O) e) = P.len e := by
  change N (P.world O (some e)-P.world O (T.parent e)) = _
  have h : Across T e (T.parent e) (some e) := .inr ⟨rfl,rfl⟩
  rw [P.field O h,N_smul,abs_of_pos (P.positive _),N_signed,pure_unit,mul_one]

variable [DecidableEq M] [DecidableEq J] [Fintype M] [Fintype J]

omit [DecidableEq M] [DecidableEq J] in
theorem original_cost (O : V) :
    (arms T).cost (P.world O) = ∑ e, P.len e := by
  unfold Pressure.Arms.cost
  exact Finset.sum_congr rfl (fun e _ => P.measured O e)

omit [Fintype M] [Fintype J] in
theorem outgoing (O : V) (j : J) (c : Colour) :
    let e := port T P.tone j c
    (arms T).out (joint j) ((arms T).diff (P.world O)) e =
      P.len e • signed (P.sign (joint j)) (pureRay c) := by
  let e := port T P.tone j c
  dsimp only
  have tone : P.tone (T.colour e) = c := port_paint _ _ _ _
  have a : joint j=T.parent e ∨ joint j=some e := port_incident _ _ _ _
  change (if joint j=T.parent e then P.world O (some e) - P.world O (T.parent e)
    else -(P.world O (some e) - P.world O (T.parent e))) = P.len e • _
  rcases a with first|last
  · have h : Across T e (joint j) (some e) := .inr ⟨first,rfl⟩
    rw [ite_eq_left first,←first,P.field O h,tone]
  · have h : Across T e (joint j) (T.parent e) := .inl ⟨last,rfl⟩
    have ne : joint j ≠ T.parent e := by rw [last];exact (no_loop _ _).symm
    rw [ite_eq_right ne,neg_sub,←last,P.field O h,tone]

def system {j : J} (start : Heads T j) (O : V) (home : Option M ≃ I) :
    Pressure.Pure (arms T) (address home) (P.world O) J where
  root := j
  j := joint
  alone a i := label_is_not_joint _ _
  ne := no_loop _
  edge := port T P.tone
  unique := port_unique T P.tone
  all := ports T P.tone
  sign a := P.sign (joint a)
  ray a k := ⟨_,P.positive _,P.outgoing O a k⟩
  tree := start.reach P.tone
  tip i := start.tip (home.symm i)
  colour i := P.tone (T.colour (leafKey T (home.symm i)))
  leaves i := by
    rw [address,terminal_port,port_of_across _ (start.across _).rev]

end Pose

end Oct.Bridge.Rooted
