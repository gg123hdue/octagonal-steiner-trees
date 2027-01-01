import OctFillGentle
import OctOppositeFork

/-! At turns of at most 45 degrees, the first two blocks beyond a leaf
lie on the same side of a diagonal through its tip. -/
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

variable {G : V → V}

def Cone (v : V) := |v.1| ≤ v.2

theorem tip_vec {v : Plane} (hv : v∈Model.six) :
    Cone (p₅.pt-v.pt) ∧ |(p₅.pt-v.pt).1| ≤ 5/4 := by
  have one := model_wide hv
  have two := base_wide hv
  refine ⟨abs_le.mpr ⟨by linarith only [one.2],by linarith only [two.2]⟩,?_⟩
  simp only [Model.six,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,abs_le] <;>
    first | (constructor <;> linarith only [r_lo,r_hi]) | (left;linarith only [r_lo,r_hi])

theorem ahead (hf : Gentle F) {v : V} (h : Cone v) : 0 ≤ (F v).2 := by
  obtain ⟨off,on⟩ := abs_le.mp h
  rcases hf v with axis|right|left
  · linarith only [axis,off,on]
  · rw [right];exact mul_nonneg u_pos.le (sub_nonneg.mpr on)
  rw [left];exact mul_nonneg u_pos.le (by linarith only [off])

private theorem support (hf : Move F)
    (h : (F (0,1)).2=1 ∨ (F (0,1)).2=u) :
    (∀ v : V, (F v).2=v.2) ∨
    ∃ d : ℝ, |d|=1 ∧ ∀ v : V, 0 ≤ v.2 → 0 ≤ (F v).2+d*(F v).1 := by
  have num := hf.euclidean (0,1)
  simp only [sqLen] at num
  have test (v : V) := move_dot hf (0,1) v
  simp only [dot,zero_mul,one_mul,zero_add] at test
  rcases h with top|turn
  · left
    have zero : (F (0,1)).1=0 := by rw [top] at num;nlinarith
    intro v
    simpa only [zero,top,zero_mul,one_mul,zero_add] using test v
  right
  have eq : (F (0,1)).1=u ∨ (F (0,1)).1= -u := by
    rw [turn] at num
    have dif : ((F (0,1)).1-u)*((F (0,1)).1+u)=0 := by
      unfold u at *
      linarith only [num,r_sq]
    simpa only [mul_eq_zero,sub_eq_zero,← sub_neg_eq_add] using dif
  rcases eq with pos|neg
  · refine ⟨1,abs_one,?_⟩
    intro v hv
    apply nonneg_of_mul_nonneg_right _ u_pos
    rw [←test v,pos,turn] at hv
    linarith only [hv]
  refine ⟨-1,by simp,?_⟩
  intro v hv
  apply nonneg_of_mul_nonneg_right _ u_pos
  rw [←test v,neg,turn] at hv
  linarith only [hv]

theorem sides (hf : Move F) (good : Gentle F) (hg : Move G) (also : Gentle G) :
    ∃ d : ℝ, |d|=1 ∧ ∀ v : V, Cone v →
      0 ≤ (F v).2+d*(F v).1 ∧ 0 ≤ (F (G v)).2+d*(F (G v)).1 := by
  have dir {M : V → V} (p : Gentle M) : (M (0,1)).2=1 ∨ (M (0,1)).2=u := by
    simpa only [sub_zero,add_zero,mul_one,or_self] using p (0,1)
  rcases support hf (dir good) with level|⟨d,hd,work⟩
  · have weak : ((fun v => F (G v)) (0,1)).2=1 ∨ ((fun v => F (G v)) (0,1)).2=u := by
      change (F (G (0,1))).2=1 ∨ _
      simp only [level];exact dir also
    have both (v : V) (hv : Cone v) (d : ℝ) (hd : |d|=1) : 0 ≤ (F v).2+d*(F v).1 := by
      have small : |(F v).1|=|v.1| := by
        have t := hf.euclidean v
        simp only [sqLen,level] at t
        exact sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mp (by rw [sq_abs,sq_abs];linarith only [t])
      rw [level]
      have low := neg_le_abs (d*(F v).1)
      rw [abs_mul,hd,one_mul,small] at low
      linarith only [low,show |v.1| ≤ v.2 from hv]
    rcases support (hf.comp hg) weak with flat|⟨d,hd,ok⟩
    · refine ⟨1,abs_one,fun v h => ⟨both _ h _ abs_one,?_⟩⟩
      have same : (G v).2=v.2 := (level _).symm.trans (flat _)
      have low : Cone (G v) := by
        unfold Cone;rw [same]
        have e := hg.euclidean v
        simp only [sqLen,same] at e
        apply le_trans _ h
        exact le_of_eq ((sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs,sq_abs];linarith only [e]))
      exact both _ low _ abs_one
    exact ⟨_,hd,fun v h => ⟨both _ h _ hd,ok _ ((abs_nonneg _).trans h)⟩⟩
  exact ⟨_,hd,fun v h => ⟨work _ ((abs_nonneg _).trans h),work _ (ahead also h)⟩⟩


variable {c : Block}

private theorem arm_low {v : V} (h : Arm v) : a.Contact (a.place p₀) (a.orient v) := by
  rcases h with rfl|rfl
  · refine ⟨(a.symmetry.norm _).trans (by simpa [Plane.dist_def,p₀,p₁] using Model.d01),
      _,site a (show p₁ ∈ Model.six by simp [Model.six]),?_⟩
    rw [placed_diff];simp [p₁,p₀]
  refine ⟨(a.symmetry.norm _).trans (by simpa [Plane.dist_def,p₀,p₂] using Model.d02),
    _,site a (show p₂ ∈ Model.six by simp [Model.six]),?_⟩
  rw [placed_diff];simp [p₂,p₀]

def Gap (a b : Block) :=
  ∀ v, Arm v → ∀ w, Arm w → 1 ≤ N (a.orient v + b.orient w)

theorem gap (p : Layout s A P) (ma : a∈P) (mb : b∈P) (ne : a≠b)
    (joint : a.place p₀=b.place p₅) : Gap a b := by
  intro v hv w hw
  have arm : b.Contact (a.place p₀) (-(b.orient w)) := by
    have old := arm_low (a:=b.opposite) hw
    rw [b.opposite_base,←joint] at old
    exact ⟨old.1,by rw [←b.opposite_sites];exact old.2⟩
  have pick := site a (show p₀∈Model.six by simp [Model.six])
  have stay := site b (show p₅∈Model.six by simp [Model.six])
  rw [←joint] at stay
  simpa only [sub_neg_eq_add] using p.incidence.contact_separation ma mb ne pick stay (arm_low hv) arm

theorem rev (h : Gap a b) : Gap b.opposite a.opposite := by
  intro v hv w hw
  change 1 ≤ N (-(b.orient v) + -(a.orient w))
  rw [←neg_add,N_neg,add_comm];exact h _ hw _ hv

theorem turn (h : Gap a b) (hf : Move F) (left : Function.LeftInverse F a.orient) :
    Gentle (fun v => F (b.orient v)) := by
  apply gentle_of_gap (hf.comp b.symmetry)
  intro v hv w hw
  have j := h _ hv _ hw
  rw [←hf.norm,hf.add_eq,left] at j
  exact j

end Bend
end Oct.Fill
#print axioms Oct.Fill.Bend.gap
#print axioms Oct.Fill.Bend.sides
