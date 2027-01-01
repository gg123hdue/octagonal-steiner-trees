import OctFineModel
import OctFineWire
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


def changes (w : Plane → ℝ) (E : List (Plane × Plane)) :=
  (E.map fun e => |w e.1 - w e.2|).sum

theorem parallel (a : Block) (f : Plane → ℝ) :
    ∃ h : ℝ, changes (fun x => rounded (f x+h)) a.rods ≤ changes f a.rods := by
  obtain ⟨h,v⟩ := round_list (a.rods.map fun e => (f e.1,f e.2))
  refine ⟨h,?_⟩
  simpa only [changes,List.map_map,Function.comp_def] using v

theorem decompose (E : List (Plane × Plane)) :
    changes axis E + changes other E = (E.map variation).sum := by
  unfold changes
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons,List.sum_cons,variation] at *
    linarith

theorem moved (a b : Block) (h k : ℝ)
    (eq : ∀ x : Plane, axis (b.place x)=axis (a.place x)+(h+axis middle) ∧
       other (b.place x)=other (a.place x)+(k+other middle)) :
    (b.rods.map jumps).sum =
      changes (fun x => rounded (axis x+h)) a.rods +
      changes (fun x => rounded (other x+k)) a.rods := by
  have sx : ∀ x, row (b.place x) = axis (a.place x)+h := by
    intro x;unfold row;linarith [(eq x).1]
  have sy : ∀ x, col (b.place x) = other (a.place x)+k := by
    intro x;unfold col;linarith [(eq x).2]
  unfold Block.rods changes
  rw [← Model.check_arms]
  generalize Model.arms = E
  simp only [push,List.map_map,Function.comp_def,jumps,length,snap,sx,sy]
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith

theorem spending {L : ℝ} (hl : 0<L) :
    ∃ v : V, ((fineBlock L hl v).rods.map jumps).sum ≤ L*((27+12*r)/28) := by
  let a := fineBlock L hl 0
  obtain ⟨h,s⟩ := parallel a axis
  obtain ⟨k,t⟩ := parallel a other
  obtain ⟨v,e⟩ := fine_pick hl (h+axis middle) (k+other middle)
  refine ⟨v,?_⟩
  rw [moved a _ h k e,← fine_cost hl 0,← decompose]
  exact add_le_add s t

end Oct.GridProof.Fine
#print axioms Oct.GridProof.Fine.spending
