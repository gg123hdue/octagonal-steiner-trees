import OctFillJointFirst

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



namespace Bend

private theorem local_height (hf : Move F) (mx : x∈b.sites) (mz : z∈b.sites)
    (hk : 0<k) (cap : ∀ y∈b.sites, dist y z=b.scale → (F (y.pt-z.pt)).2 ≤ k) :
    (F (x.pt-z.pt)).2 ≤ 3*k := by
  let H := fun i => (F ((b.place i).pt-z.pt)).2
  have calcH (j : Plane) : H j =
      (F ((b.place p₀).pt-z.pt)).2 + (b.scale • F (b.orient (j.pt-p₀.pt))).2 := by
    unfold H
    rw [← hf.scalar,← placed_diff,←Prod.snd_add,←hf.add_eq]
    exact congrArg (fun w => (F w).2) (by abel)
  have three : H p₃=H p₁+H p₂-H p₀ := by
    simp only [calcH,p₀,p₁,p₂,p₃,sub_zero,b.symmetry.add_eq,hf.add_eq,smul_add,
      Prod.snd_add,b.symmetry.zero_eq,hf.zero_eq,smul_zero,Prod.snd_zero]
    ring
  have four : H p₄=2*H p₂-H p₀ := by
    simp only [calcH,p₀,p₂,p₄,sub_zero,b.symmetry.add_eq,hf.add_eq,smul_add,
      Prod.snd_add,b.symmetry.zero_eq,hf.zero_eq,smul_zero,Prod.snd_zero]
    ring
  have five : H p₅=2*H p₂+H p₁-2*H p₀ := by
    simp only [calcH,p₀,p₁,p₂,p₅,sub_zero,b.symmetry.add_eq,hf.add_eq,smul_add,
      Prod.snd_add,b.symmetry.zero_eq,hf.zero_eq,smul_zero,Prod.snd_zero]
    ring
  have small {i j : Plane} (hz : z=b.place i) (mj : j∈Model.six) (fee : dist i j=1) : H j≤k := by
    exact cap _ (site _ mj) (by rw [hz,dist_comm,b.lengths,fee,mul_one])
  have zero {i : Plane} (hz : z=b.place i) : H i=0 := by
    unfold H;rw [hz,sub_self,hf.zero_eq];rfl
  obtain ⟨i,hi,hi'⟩ := mem_image.mp mz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mx
  rw [←check_terminals] at hi hj
  have m0 : p₀∈Model.six := by simp [Model.six]
  have m1 : p₁∈Model.six := by simp [Model.six]
  have m2 : p₂∈Model.six := by simp [Model.six]
  have m3 : p₃∈Model.six := by simp [Model.six]
  have m4 : p₄∈Model.six := by simp [Model.six]
  have m5 : p₅∈Model.six := by simp [Model.six]
  change H j≤3*k
  simp only [Model.six,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · have lo := small hi'.symm m1 Model.d01
    have up := small hi'.symm m2 Model.d02
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [zero hi'.symm,lo,up,three,four,five,hk]
  · have lo := small hi'.symm m0 ((dist_comm _ _).trans Model.d01)
    have up := small hi'.symm m3 Model.d13
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [zero hi'.symm,lo,up,three,four,five,hk]
  · have lo := small hi'.symm m0 ((dist_comm _ _).trans Model.d02)
    have up := small hi'.symm m4 Model.d24
    have side := small hi'.symm m3 Model.d23
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [zero hi'.symm,lo,up,side,three,four,five,hk]
  · have lo := small hi'.symm m1 ((dist_comm _ _).trans Model.d13)
    have up := small hi'.symm m5 Model.d35
    have side := small hi'.symm m2 ((dist_comm _ _).trans Model.d23)
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [zero hi'.symm,lo,up,side,three,four,five,hk]
  · have lo := small hi'.symm m2 ((dist_comm _ _).trans Model.d24)
    have up := small hi'.symm m5 Model.d45
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [zero hi'.symm,lo,up,three,four,five,hk]
  have lo := small hi'.symm m3 ((dist_comm _ _).trans Model.d35)
  have up := small hi'.symm m4 ((dist_comm _ _).trans Model.d45)
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [zero hi'.symm,lo,up,three,four,five,hk]

theorem joint_height (p : Layout s A P) (ma : a∈P) (mb : b∈P) (ne : a≠b)
    (share : a.place p₀∈b.sites) (hf : Move F) (inv : Function.LeftInverse F a.orient)
    (mx : x∈b.sites) :
    (F (x.pt-(a.place p₀).pt)).2 ≤ 3*(a.scale/8) :=
  local_height hf mx share (by linarith [a.pos]) (fun _ my => neighbour p ma mb ne share hf inv my)

end Bend
end Oct.Fill
#print axioms Oct.Fill.Bend.joint_height
