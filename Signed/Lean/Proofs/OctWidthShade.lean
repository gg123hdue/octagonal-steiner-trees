import OctWidthRecovery
import OctLatticeSupportJointSeed
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Oct.Narrow.Width
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Oct.Motion.PlaneLift Finset Oct.Images
open Oct.Proximity Oct.NearBlocks Oct.Recover Oct.Direct Oct.Bridge.Rooted
open scoped Classical
local notation "V" => ℝ × ℝ
variable {s t : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
  {a b : Block} {x y z : Plane} {d f g : V} {l k : ℝ}

variable {S D : ℝ} {w h : V} {m : ℝ}


variable {n : ℕ}

open Oct.Model Metric


def shade : V := (-1,q)
def strip (z : Plane) := 0 ≤ dot shade z.pt ∧ dot shade z.pt ≤ 2*r-1

theorem shade_price (v : V) : dot shade v ≤ N v := by
  have h := Oct.Pressure.cov_le (1,false) v
  simpa [Oct.Pressure.cov,Oct.Pressure.normal,shade,dot,q,Oct.Pressure.dot] using h

theorem scalar_dot (t : ℝ) (f v : V) : dot f (t • v) = t * dot f v := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring

theorem strip_arms {i : Plane × Plane} (h : i ∈ Model.arms) : strip i.1 ∧ strip i.2 := by
  have pp₀ : strip p₀ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    linarith [r_sq,r_lo,r_hi]
  have pp₁ : strip p₁ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  have pp₂ : strip p₂ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  have pp₃ : strip p₃ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  have pp₄ : strip p₄ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  have pp₅ : strip p₅ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  have jj₀ : strip J₀ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    linarith [r_sq,r_lo,r_hi]
  have jj₁ : strip J₁ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  have jj₂ : strip J₂ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  have jj₃ : strip J₃ := by
    norm_num [strip,dot,shade,q,p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c,J₀,J₁,J₂,J₃,Model.w]
    constructor <;> linarith [r_sq,r_lo,r_hi]
  simp only [Model.arms,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [pp₀,pp₁,pp₂,pp₃,pp₄,pp₅,jj₀,jj₁,jj₂,jj₃,and_self]

theorem part_interval (hx : x ∈ part b) :
    0 ≤ dot (b.orient shade) (x.pt-(b.place p₀).pt) ∧
    dot (b.orient shade) (x.pt-(b.place p₀).pt) ≤ b.scale*(2*r-1) := by
  have here {u : Plane} (h : strip u) :
      0 ≤ dot (b.orient shade) ((b.place u).pt-(b.place p₀).pt) ∧
      dot (b.orient shade) ((b.place u).pt-(b.place p₀).pt) ≤ b.scale*(2*r-1) := by
    simp only [Block.place,add_sub_add_left_eq_sub,← smul_sub,← b.symmetry.sub,p₀,sub_zero,
      scalar_dot,Joint.isometry b.symmetry]
    exact ⟨mul_nonneg b.pos.le h.1,mul_le_mul_of_nonneg_left h.2 b.pos.le⟩
  obtain ⟨e,h,xp⟩ := hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rw [← Model.check_arms] at hi
  change x ∈ Plane.chords.join (b.place i.1) (b.place i.2) at xp
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := xp
  obtain ⟨L,R⟩ := strip_arms hi
  have a := here L
  have c := here R
  simp only [Plane.segmentMap,Lattice.dot_sub,Lattice.dot_add,scalar_dot] at a c ⊢
  have tc := sub_nonneg.mpr ht'
  constructor
  · linarith only [mul_nonneg tc a.1,mul_nonneg ht c.1]
  linarith only [mul_le_mul_of_nonneg_left a.2 tc,mul_le_mul_of_nonneg_left c.2 ht]

end Oct.Narrow.Width
#print axioms Oct.Narrow.Width.part_interval
