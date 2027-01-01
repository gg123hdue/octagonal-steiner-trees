import OctExampleSharp

/-! The four two-sided examples, at one explicit positive radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Example
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane}


open Oct.LocalBound

theorem ready {j : ℕ} {active : Bool} (pass : crossOK j active) : Ready (plans j active) := by
  simp only [crossOK,Bool.and_eq_true] at pass
  have left := ((wing j active false).correct pass.1.1.1).allSafe
  have right := ((wing j active true).correct pass.1.1.2).allSafe
  unfold Ready plans
  rw [List.all_append]
  rw [show (wing j active false).list.all Pose.safe = true from left,
    show (wing j active true).list.all Pose.safe = true from right]
  rfl

theorem checked (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) :
    layoutAudit n ∧ auditPair n ∧ (∀ α, (tree (plans n α)).length=2*n) ∧
      decode (wing n false false).root.anchor = decode ((0,0),(0,0)) ∧
      decode (wing n true false).root.anchor = decode (start n) := by
  interval_cases n
  · exact ⟨audit1,tube1,by intro b;cases b <;> rfl,rfl,rfl⟩
  · exact ⟨audit2,tube2,by intro b;cases b <;> rfl,rfl,rfl⟩
  · exact ⟨audit3,tube3,by intro b;cases b <;> rfl,rfl,rfl⟩
  exact ⟨audit4,tube4,by intro b;cases b <;> rfl,rfl,rfl⟩

theorem attaining (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) :
    ∃ (s t : Finset Plane) (A B : Assembly.Matrix) (P Q : List Block), Layout s A P ∧ Layout t B Q ∧ P.length=2*n ∧ Q.length=2*n ∧
      Room P err ∧ Room Q err ∧ Metric.hausdorffDist (ink P) (ink Q) = err ∧
        Metric.hausdorffDist (↑s : Set Plane) (↑t : Set Plane)=cap n * err := by
  obtain ⟨lay,tubes,cost,x0,y1⟩ := checked n hn h4
  simp only [layoutAudit,auditPair,Bool.and_eq_true] at lay tubes
  obtain ⟨s,A,p,mark,lp⟩ := build_ok n false lay.1
  obtain ⟨t,B,q,shared,lq⟩ := build_ok n true lay.2
  have a := ready lay.1
  have b := ready lay.2
  rw [x0] at mark
  rw [y1] at shared
  obtain ⟨low,high⟩ := drift hn h4
  exact ⟨_,_,_,_,_,_,p,q,cost false,cost true,lp,lq,
    saturate p q lp lq (cost false) (cost true) (compare_sound a b tubes.1)
      (compare_sound b a tubes.2) (far_terminal p q mark shared lp low high)⟩

end Oct.Example
#print axioms Oct.Example.attaining
