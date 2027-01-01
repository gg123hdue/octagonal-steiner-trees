import OctProximitySharpLocal
import OctBlockNamesTree

/-! Pointwise displacement data for a pair of equally oriented model copies. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Firm
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {D : ℝ}


open Oct.Proximity Oct.Model
variable {i j : Plane}

def nodes : Finset Plane := {J₀,J₁,J₂,J₃}

def Strip (a b : Block) (i : Plane) (d : V) (D : ℝ) : Prop :=
  ∃ n : ℝ, N ((a.place i).pt-(b.place i).pt+n • a.orient d) ≤ D

structure Fit (a b : Block) (D : ℝ) : Prop where
  orient : b.orient = a.orient
  change : |a.scale-b.scale| ≤ (4/3)*D
  junctions : ∀ i ∈ nodes, dist (a.place i) (b.place i) ≤ r*D ∧
    Strip a b i (0,-1) D ∧ Strip a b i (-u,u) D ∧ Strip a b i (u,u) D

theorem Fit.shift (e : Fit a b D) (i j : Plane) :
    (b.place i).pt-(a.place i).pt =
      ((b.place j).pt-(a.place j).pt)+(b.scale-a.scale) • a.orient (i.pt-j.pt) := by
  simp only [Block.place,e.orient,a.symmetry.sub,sub_smul,smul_sub]
  abel

theorem tip_hub (hi : i ∈ Model.six) :
    ∃ j ∈ nodes, dist i j ≤ 1/2 := by
  simp only [Model.six,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨J₀,by simp [nodes],arm0.le⟩
  · exact ⟨J₀,by simp [nodes],arm1.le⟩
  · exact ⟨J₁,by simp [nodes],by linarith [arm2]⟩
  · exact ⟨J₂,by simp [nodes],by linarith [arm3]⟩
  · exact ⟨J₃,by simp [nodes],arm4.le⟩
  exact ⟨J₃,by simp [nodes],arm5.le⟩

theorem Fit.ends (e : Fit a b D) (i : Plane) (hi : i ∈ Model.six) :
    dist (a.place i) (b.place i) ≤ 3*D := by
  obtain ⟨j,mj,tiny⟩ := tip_hub hi
  have bound := (e.junctions j mj).1
  rw [dist_comm,Plane.dist_def] at bound
  have non : 0 ≤ D := by linarith [abs_nonneg (a.scale-b.scale),e.change]
  rw [dist_comm,Plane.dist_def,e.shift i j]
  apply (N_add_le _ _).trans
  rw [N_smul,a.symmetry.norm,abs_sub_comm,← Plane.dist_def i j]
  linarith [mul_le_mul e.change tiny dist_nonneg (by positivity),mul_le_mul_of_nonneg_right r_hi.le non]

theorem Fit.affine (e : Fit a b D) : ∃ s h : ℝ, ∀ i : Plane,
    (b.place i).pt-(a.place i).pt = a.orient ((s,h)+(b.scale-a.scale) • i.pt) := by
  obtain ⟨inv,_,_,right⟩ := a.symmetry.inverse
  let v := inv (b.base-a.base)
  refine ⟨v.1,v.2,?_⟩
  intro i
  rw [a.symmetry.add_eq,a.symmetry.scalar,show (v.1,v.2) = v from rfl,show a.orient v=b.base-a.base by exact right _]
  simp only [Block.place,e.orient,sub_smul]
  abel

theorem Fit.axes (e : Fit a b D)
    (base : (b.place i).pt-(a.place i).pt = a.orient (l,k)) (hi : i ∈ nodes) :
    |l| ≤ D ∧ |l|+|k| ≤ r*D := by
  obtain ⟨_,⟨i0,h0⟩,⟨i1,h1⟩,⟨i2,h2⟩⟩ := e.junctions i hi
  rw [← neg_sub,base,← a.symmetry.neg,← a.symmetry.scalar,← a.symmetry.add_eq,a.symmetry.norm] at h0 h1 h2
  have zero := (fst_le_N _).trans h0
  simp at zero
  refine ⟨zero,?_⟩
  have sides (z : V) (m : N z ≤ D) : |z.1|+|z.2| ≤ r*D := by
    have both := N_major_x z
    have also := N_major_y z
    unfold q at both also
    have rr : 0 < r := by linarith [r_lo]
    apply le_of_mul_le_mul_left _ rr
    have key := congrArg (fun t : ℝ => t*D) r_sq
    change r^2*D = 2*D at key
    linarith only [both,also,m,key]
  have a1 := sides _ h1
  have a2 := sides _ h2
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a1 a2
  rcases le_total 0 l with h|h <;> rcases le_total 0 k with j|j <;>
    first | rw [abs_of_nonneg h,abs_of_nonneg j] | rw [abs_of_nonneg h,abs_of_nonpos j] | rw [abs_of_nonpos h,abs_of_nonneg j] | rw [abs_of_nonpos h,abs_of_nonpos j]
  all_goals linarith [le_abs_self (-l+i1*(-u)),le_abs_self (-k+i1*u),neg_le_abs (-l+i1*(-u)),
    neg_le_abs (-k+i1*u),le_abs_self (-l+i2*u),le_abs_self (-k+i2*u),
    neg_le_abs (-l+i2*u),neg_le_abs (-k+i2*u)]

theorem Fit.local_data (e : Fit a b D) :
    ∃ s h : ℝ, (∀ i : Plane, (b.place i).pt-(a.place i).pt = a.orient ((s,h)+(b.scale-a.scale) • i.pt)) ∧
      ∀ i ∈ ({J₀,J₁,J₂,J₃} : Finset Plane),
        |s+(b.scale-a.scale)*i.pt.1| ≤ D ∧
        |s+(b.scale-a.scale)*i.pt.1|+|h+(b.scale-a.scale)*i.pt.2| ≤ r*D := by
  obtain ⟨s,h,v⟩ := e.affine
  exact ⟨s,h,v,fun i mi => e.axes (v i) mi⟩

end Oct.Firm
#print axioms Oct.Firm.Fit.local_data
#print axioms Oct.Firm.Fit.ends
