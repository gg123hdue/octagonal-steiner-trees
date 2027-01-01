import OctDirectCompact
import OctLatticePaths
import OctSymmetry

/-! Recovery of the model names from the distances of its tips. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Oct.Lattice.Assembly.Block
open Oct.Marked Finset Motion.PlaneLift Oct.Model
open scoped Classical
local notation "V" => (ℝ × ℝ)
variable {a d : Block} {x y : Plane}

def opposite (a : Block) : Block :=
  ⟨(a.place p₅).pt,a.scale,a.pos,fun v => -(a.orient v),neg_move.comp a.symmetry⟩

theorem opposite_place (a : Block) (x : Plane) :
    a.opposite.place x = a.place ⟨p₅.pt - x.pt⟩ := by
  apply Plane.ext
  simp only [opposite,place,a.symmetry.sub,smul_sub,smul_neg]
  abel

theorem opposite_scale (a : Block) : a.opposite.scale = a.scale := rfl

theorem opposite_base (a : Block) : a.opposite.place p₀ = a.place p₅ := by
  rw [opposite_place];simp [p₀]

theorem opposite_last (a : Block) : a.opposite.place p₅ = a.place p₀ := by
  rw [opposite_place];simp [p₀]

private theorem diameter_pair (hx : x ∈ Six.terminals) (hy : y ∈ Six.terminals)
    (eq : dist x y = 2+u) : (x=p₀ ∧ y=p₅) ∨ (x=p₅ ∧ y=p₀) := by
  rw [← check_terminals] at hx hy
  simp only [Model.six,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ |
      (simp only [dist_self,d01,d02,d03,d04,d05,d12,d13,d14,d15,d23,d24,d25,d34,d35,d45,
        (dist_comm p₁ p₀).trans d01,(dist_comm p₂ p₀).trans d02,(dist_comm p₃ p₀).trans d03,
        (dist_comm p₄ p₀).trans d04,(dist_comm p₂ p₁).trans d12,(dist_comm p₃ p₁).trans d13,
        (dist_comm p₄ p₁).trans d14,(dist_comm p₅ p₁).trans d15,(dist_comm p₃ p₂).trans d23,
        (dist_comm p₄ p₂).trans d24,(dist_comm p₅ p₂).trans d25,(dist_comm p₄ p₃).trans d34,
        (dist_comm p₅ p₃).trans d35,(dist_comm p₅ p₄).trans d45] at eq
       unfold u at eq
       linarith only [eq,r_lo,r_hi])

theorem mark0 (a : Block) : a.place p₀ ∈ a.sites :=
  mem_image.mpr ⟨_,by rw [← check_terminals];simp [Model.six],rfl⟩

theorem mark1 (a : Block) : a.place p₁ ∈ a.sites :=
  mem_image.mpr ⟨_,by rw [← check_terminals];simp [Model.six],rfl⟩

theorem mark5 (a : Block) : a.place p₅ ∈ a.sites :=
  mem_image.mpr ⟨_,by rw [← check_terminals];simp [Model.six],rfl⟩

theorem same_scale (same : a.sites = d.sites) : a.scale = d.scale := by
  have k := a.price_eq
  rw [same,d.price_eq] at k
  linarith

theorem match_tips (same : a.sites = d.sites) :
    (a.place p₀ = d.place p₀ ∧ a.place p₅ = d.place p₅) ∨
    (a.place p₀ = d.place p₅ ∧ a.place p₅ = d.place p₀) := by
  obtain ⟨x,hx,k⟩ := mem_image.mp (show a.place p₀ ∈ d.sites from same ▸ a.mark0)
  obtain ⟨y,hy,l⟩ := mem_image.mp (show a.place p₅ ∈ d.sites from same ▸ a.mark5)
  have e := d.lengths x y
  rw [k,l,a.lengths,same_scale same,d05] at e
  rcases diameter_pair hx hy (mul_left_cancel₀ d.pos.ne' e.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨k.symm,l.symm⟩
  exact .inr ⟨k.symm,l.symm⟩

theorem next_tip (same : a.sites = d.sites) (start : a.place p₀ = d.place p₀)
    (last : a.place p₅ = d.place p₅) : a.place p₁ = d.place p₁ := by
  obtain ⟨x,hx,m⟩ := mem_image.mp (show a.place p₁ ∈ d.sites from same ▸ a.mark1)
  have l := d.lengths p₀ x
  have k := d.lengths x p₅
  rw [m,← start,a.lengths,same_scale same,d01] at l
  rw [m,← last,a.lengths,same_scale same,d15] at k
  have e := mul_left_cancel₀ d.pos.ne' l.symm
  have g := mul_left_cancel₀ d.pos.ne' k.symm
  rw [← check_terminals] at hx
  simp only [Model.six,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [dist_self] at e;norm_num at e
  · exact m.symm
  · rw [d25] at g;unfold u at g;linarith [r_hi]
  · rw [d03] at e;linarith [u_pos]
  · rw [d04] at e;norm_num at e
  rw [dist_self] at g;norm_num at g

private theorem span_bc (v : V) : ∃ l k : ℝ, v = l • Model.b + k • Model.c := by
  let D := Model.b.1*Model.c.2-Model.b.2*Model.c.1
  have pos : 0 < D := by
    simp only [D,Model.b,Model.c]
    nlinarith only [r_lo,r_sq]
  refine ⟨(v.1*Model.c.2-v.2*Model.c.1)/D,(Model.b.1*v.2-Model.b.2*v.1)/D,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp <;> unfold D <;> ring

theorem agree (scale : a.scale = d.scale) (start : a.place p₀ = d.place p₀)
    (next : a.place p₁ = d.place p₁) (last : a.place p₅ = d.place p₅) : a.place = d.place := by
  have base : a.base = d.base := by
    simpa [place,p₀,a.symmetry.zero_eq,d.symmetry.zero_eq] using congrArg Plane.pt start
  have ray {x : Plane} (k : a.place x = d.place x) : a.orient x.pt = d.orient x.pt := by
    have t := congrArg Plane.pt k
    simp only [place,base,scale,add_right_inj] at t
    exact smul_right_injective _ d.pos.ne' t
  have one : a.orient Model.b = d.orient Model.b := ray next
  have two : a.orient Model.c = d.orient Model.c := by
    have k := ray last
    simp only [p₅,a.symmetry.add_eq,d.symmetry.add_eq,one,add_left_inj] at k
    apply Prod.ext
    · have l := congrArg Prod.fst k
      simp only [Prod.fst_add] at l
      linarith only [l]
    have l := congrArg Prod.snd k
    simp only [Prod.snd_add] at l
    linarith only [l]
  funext x
  apply Plane.ext
  obtain ⟨i,j,eq⟩ := span_bc x.pt
  simp only [place,base,scale,eq,a.symmetry.add_eq,d.symmetry.add_eq,a.symmetry.scalar,d.symmetry.scalar,one,two]

end Oct.Lattice.Assembly.Block

#print axioms Oct.Lattice.Assembly.Block.agree
#print axioms Oct.Lattice.Assembly.Block.match_tips
