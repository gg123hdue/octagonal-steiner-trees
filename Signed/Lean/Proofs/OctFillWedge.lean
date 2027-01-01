import OctFillChain

/-! Inspect only the neighbours that are tight for the path test. A closed
135-degree sector at one mark suffices. At any horizontal extremum,
failure implies tight contacts on both opposite steep faces. -/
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


theorem wide {w : V} (above : 0 ≤ w.2) (side : -w.2 ≤ w.1) : Triple w := by
  unfold Triple
  rw [N_as_max,abs_of_nonneg above]
  rcases le_total |w.1| w.2 with small|large
  · have eq : |w.1| + q*w.2 ≤ q*|w.1|+w.2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr q_lt.le) (sub_nonneg.mpr small)]
    rw [max_eq_right eq]
    rcases le_total 0 w.1 with pos|neg
    · left;rw [abs_of_nonneg pos]
    right;left;rw [abs_of_nonpos neg];ring
  by_cases tie : w.1 < 0
  · rw [abs_of_nonpos tie.le] at large
    have eq : -w.1=w.2 := by linarith only [side,large]
    right;left;rw [abs_of_nonpos tie.le,eq,max_eq_right (by linarith)];linarith only [congrArg (fun x => q*x) eq]
  right;right
  have nn := le_of_not_gt tie
  rw [abs_of_nonneg nn] at large ⊢
  exact max_eq_left (by linarith only [mul_nonneg (sub_nonneg.mpr q_lt.le) (sub_nonneg.mpr large)])

theorem wedge (mz : z ∈ s) (move : Move F)
    (control : ∀ x ∈ s, x ≠ z → dist x z = level s x z →
      ∃ v, F v=z.pt-x.pt ∧ 0≤v.2 ∧ -v.2≤v.1) : Outlet s := by
  refine ⟨_,mz,_,move,?_⟩
  intro x hx ne meet
  obtain ⟨v,e,p,r⟩ := control _ hx ne meet
  exact ⟨v,e,wide p r⟩

theorem top (mz : z ∈ s) (endpt : ∀ x ∈ s, x.pt.1 ≤ z.pt.1)
    (nocontact : ∀ x ∈ s, x ≠ z → dist x z = level s x z →
      z.pt.2-x.pt.2 ≤ z.pt.1-x.pt.1) : Outlet s := by
  apply wedge mz (flipY_move.comp swap_move)
  intro x hx ne meet
  exact ⟨(-(z.pt.2-x.pt.2),z.pt.1-x.pt.1),by ext <;> simp,
    sub_nonneg.mpr (endpt _ hx),neg_le_neg (nocontact _ hx ne meet)⟩

theorem bottom (mz : z ∈ s) (endpt : ∀ x ∈ s, x.pt.1 ≤ z.pt.1)
    (nocontact : ∀ x ∈ s, x ≠ z → dist x z = level s x z →
      x.pt.2-z.pt.2 ≤ z.pt.1-x.pt.1) : Outlet s := by
  apply wedge mz swap_move
  intro x hx ne meet
  exact ⟨(z.pt.2-x.pt.2,z.pt.1-x.pt.1),rfl,sub_nonneg.mpr (endpt _ hx),
    by linarith only [nocontact _ hx ne meet]⟩

theorem blocked (bad : ¬Outlet s) (mz : z ∈ s) (endpt : ∀ x ∈ s, x.pt.1 ≤ z.pt.1) :
    (∃ x ∈ s, x ≠ z ∧ dist x z = level s x z ∧ z.pt.1-x.pt.1 < z.pt.2-x.pt.2) ∧
    (∃ x ∈ s, x ≠ z ∧ dist x z = level s x z ∧ z.pt.1-x.pt.1 < x.pt.2-z.pt.2) := by
  have one := mt (top mz endpt) bad
  have two := mt (bottom mz endpt) bad
  push Not at one two
  exact ⟨one,two⟩

theorem model_wide {p : Plane} (m : p ∈ Model.six) :
    0 ≤ (p₅.pt-p.pt).2 ∧ -(p₅.pt-p.pt).2 ≤ (p₅.pt-p.pt).1 := by
  simp only [Model.six,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [p₀,p₁,p₂,p₃,p₄,p₅,Model.b,Model.c] <;> constructor <;> linarith only [r_lo,r_hi]

theorem host (p : Layout s A P) (mb : b ∈ P)
    (slack : ∀ x ∈ s, x ∉ b.sites → level s x (b.place p₅) < dist x (b.place p₅)) : Outlet s := by
  have tip := site b (show p₅ ∈ Model.six by simp [Model.six])
  apply wedge (p.tree.cover.member mb tip) b.symmetry
  intro x hx _ hit
  have inBlock : x ∈ b.sites := by by_contra miss;exact (slack _ hx miss).ne hit.symm
  obtain ⟨u,hu,rfl⟩ := mem_image.mp inBlock
  obtain ⟨a,c⟩ := model_wide (check_terminals.symm ▸ hu)
  refine ⟨b.scale • (p₅.pt-u.pt),?_,?_,?_⟩
  · rw [b.symmetry.scalar,b.symmetry.sub];simp [Block.place,smul_sub]
  · exact mul_nonneg b.pos.le a
  simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left c b.pos.le

end Oct.Fill
#print axioms Oct.Fill.host
#print axioms Oct.Fill.blocked
