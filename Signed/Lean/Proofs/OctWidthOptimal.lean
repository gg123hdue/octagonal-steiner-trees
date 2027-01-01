import OctWidthExample

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Oct.Recover.Precise
open Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Oct.Marked Finset Sector
open scoped Classical
variable {s : Finset Plane} {P : List Block} {a b : Block} {x y z z' : Plane}
    {d e : ℝ} {v w : V} {F G : V → V} {i j : ℕ}


open Example3
open Oct.Model
def PerpValid (K : ℝ) : Prop :=
  ∀ {s : Finset Plane} {A : Assembly.Matrix} {P : List Block} {a b : Block} {x y z z' : Plane},
    Layout s A P → a ∈ P → b ∈ P → a ≠ b →
    z ∈ a.sites → z' ∈ b.sites → (z,x) ∈ a.rods → (z',y) ∈ b.rods →
    dot (x.pt-z.pt) (y.pt-z'.pt) = 0 → min a.scale b.scale ≤ K * dist z z'

theorem origin (a : Block) : (a.place p₀,a.place J₀) ∈ a.rods := by
  rw [Oct.Example.coded_rods]
  exact List.mem_map.mpr ⟨(0,6),by simp [Oct.Example.allRods],rfl⟩

theorem perpendicular :
    dot ((finalB.realize.place J₀).pt - (finalB.realize.place p₀).pt)
      ((initial.realize.place J₀).pt - (initial.realize.place p₀).pt) = 0 := by
  simp only [Block.place,add_sub_add_left_eq_sub,heights.1,heights.2,one_smul]
  change dot ((-(-(J₀.pt.2,J₀.pt.1)))-(-(-(p₀.pt.2,p₀.pt.1)))) (J₀.pt-p₀.pt) = 0
  norm_num [dot,p₀,J₀]

theorem achieves :
    ∃ (s : Finset Plane) (A : Assembly.Matrix) (P : List Block) (a b : Block) (x y z z' : Plane), Layout s A P ∧ s.card=16 ∧ P.length=3 ∧ a ∈ P ∧ b ∈ P ∧ a ≠ b ∧
      z ∈ a.sites ∧ z' ∈ b.sites ∧ (z,x) ∈ a.rods ∧ (z',y) ∈ b.rods ∧
      dot (x.pt-z.pt) (y.pt-z'.pt) = 0 ∧ a.scale=1 ∧ b.scale=1 ∧ dist z z'=1-u := by
  obtain ⟨s,A,h⟩ := build
  have count : s.card=16 := by simpa using h.incidence.rank
  have neq : finalB.realize ≠ initial.realize := by
    intro e
    have w := Example3.price
    rw [e,dist_self] at w
    unfold u at w;linarith [r_hi]
  exact ⟨s,A,_,finalB.realize,initial.realize,_,_,_,_,h,count,rfl,by simp,by simp,neq,
    site _ (by simp [Model.six]),site _ (by simp [Model.six]),origin _,origin _,
    perpendicular,heights.2,heights.1,Example3.price⟩

theorem optimal : IsLeast {K : ℝ | PerpValid K} (2+r) := by
  constructor
  · intro s A P a b x y z z' p ma mb ne za zb mx my orth
    exact near_perp p.incidence ma mb ne za zb mx my orth
  intro K hk
  obtain ⟨s,A,P,a,b,x,y,z,z',p,_,_,ma,mb,ne,za,zb,mx,my,h,e,f,g⟩ := achieves
  have le := (show PerpValid K from hk) p ma mb ne za zb mx my h
  rw [e,f,min_self,g] at le
  apply le_of_mul_le_mul_right _ (show 0 < 1-u by unfold u;linarith [r_hi])
  exact le_trans (by unfold u;linarith [r_sq]) le

end Oct.Recover.Precise
#print axioms Oct.Recover.Precise.optimal
#print axioms Oct.Recover.Precise.achieves
