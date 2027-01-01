import BridgeRoad
import BridgePressure
/-! The counterclockwise color order and the right bend at every original junction, in the reflected Euclidean chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray)


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f g : M ⊕ J} {j : J} {x y z : Node M J} {a b : Option M}
  {u v w : Limb M J} {m n : ℕ} {l : List (Node M J)}

def tick (k : ℕ) := if k = 2 then 2 else 1

namespace Pose
variable (P : Pose T) (O : V)

abbrev physical := reflect P.ref ∘ P.world O

theorem physical_step (h : Across T e x y) :
    P.physical O y - P.physical O x =
      P.len e • signed (P.sign x) (pureRay (P.ink (T.colour e))) := by
  have eq (v : V) : reflect P.ref (rectify T P.pivot P.t false v) =
      rectify T P.pivot P.t P.ref v := by
    rw [rectify,rectify,reflect_smul];rfl
  rw [physical,Function.comp_apply,Function.comp_apply,world,world,
    ← reflect_sub,add_sub_add_left_eq_sub,reflect_sub,eq,eq,
    ←(rectify_move T P.pivot P.t P.ref).sub,h.vector,rectify,standard_smul,
    pure _ _ P.mode,smul_smul,←mul_assoc,sign_value,ray_zero,sign,ink]
  cases Rooted.positive T P.pivot x <;> simp [signed]

theorem physical_angle (h : Across T e x y) :
    Bearing (P.physical O y - P.physical O x)
      (direction (P.sign x) (P.ink (T.colour e))) := by
  rw [P.physical_step O h,← compass_pure]
  exact (compass_bearing (direction_lt _ _)).smul (P.positive _)

theorem corner_pair (a : Across T e (joint j) x) (b : Across T f (joint j) y)
    (ccw : P.tag f = (P.tag e+1)%3) :
    0 < Oct.Lattice.det (P.physical O x-P.physical O (joint j))
      (P.physical O y-P.physical O (joint j)) ∧
    Wind.Gauge.Bend (P.physical O (joint j)-P.physical O x)
      (P.physical O y-P.physical O (joint j)) (tick (P.tag e)) := by
  let h := direction (P.sign (joint j)) (P.ink (T.colour e))
  let k := direction (P.sign (joint j)) (P.ink (T.colour f))
  let n := tick (P.tag e)
  have valid : 0 < n ∧ n < 4 := by unfold n tick;split <;> omega
  have right : ((h + (4-n)) % 8) = k := by
    have aux : ∀ (b : Bool) (i k : Fin 3), k.val=(i.val+1)%3 →
        (direction b i + (4-tick i.val))%8=direction b k := by decide
    exact aux _ _ _ ccw
  have ax := P.physical_angle O a
  have by' : Bearing (P.physical O y-P.physical O (joint j)) ((k:ℝ)+0) :=
    by simpa [k] using P.physical_angle O b
  have ang := Bearing.lift right by'
  have low : (0:ℝ) < n := by exact_mod_cast valid.1
  have high : (n:ℝ) < 4 := by exact_mod_cast valid.2
  rw [Nat.cast_add,Nat.cast_sub valid.2.le,Nat.cast_ofNat,add_zero] at ang
  change Bearing _ (h:ℝ) at ax
  refine ⟨Wind.bearing_pos ax ang (by linarith) (by linarith),
    Or.inr ⟨low,high,_,ang,?_⟩⟩
  rw [show (h:ℝ)+(4-(n:ℝ))+(n:ℝ)=h+4 by ring,
    show P.physical O (joint j)-P.physical O x =
      -(P.physical O x-P.physical O (joint j)) by abel]
  exact Wind.ahead ax

theorem physical_det (a : Across T e (joint j) x) (b : Across T f (joint j) y)
    (ccw : P.tag f = (P.tag e+1)%3) :
    0 < Oct.Lattice.det (P.physical O x-P.physical O (joint j))
      (P.physical O y-P.physical O (joint j)) :=
  (P.corner_pair O a b ccw).1

theorem physical_bend (j : J) (ccw : P.tag f = (P.tag e+1)%3) :
    Corners T (P.physical O) e j f (tick (P.tag e)) :=
  fun _ _ a b => (P.corner_pair O a.rev b ccw).2

end Pose

end Oct.Bridge.Rooted
