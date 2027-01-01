import OctFillTransfer

/-! A test allowing different scales and orientations. Only tight pairs are
restricted, and only their normalized directions are inspected. -/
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

def PriceLattice (s : Finset Plane) (L : ℝ) (F : V → V) : Prop :=
  ∀ x ∈ s, ∀ z ∈ s, x ≠ z → dist x z = level s x z →
    ∃ k : ℝ, 0<k ∧ L*dist x z≤k ∧ ∃ i : Grid, F (k • vector i)=z.pt-x.pt

private theorem lattice_direction (pos : 0<l) (height : 0 ≤ q*(l • vector i).1+(l • vector i).2)
    (nz : i≠0) (small : N (vector i) ≤ 1) : Triple (l • vector i) := by
  have ord : 0 ≤ rank i := by
    have card : 0 ≤ (i.1:ℝ)+i.2/2 := by
      rw [← form_b]
      apply nonneg_of_mul_nonneg_right _ pos
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at height
      linarith only [height]
    have rt : (0:ℝ) ≤ 2*i.1+(i.2:ℝ) := by linarith
    unfold rank;exact_mod_cast rt
  have cases : i = (1,0) ∨ i = (0,1) ∨ i = (1,-1) := by
    rcases short_list i small nz with c|c|c|c|c|c <;> simp [c,rank] at ord ⊢
  rw [Triple,N_smul,abs_of_pos pos]
  obtain ⟨a,b,c⟩ := support_floor (vector i)
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rcases cases with rfl|rfl|rfl
  · left
    have e : q*(vector (1,0)).1+(vector (1,0)).2=1 := by rw [form_b];norm_num
    linarith only [mul_le_mul_of_nonneg_left small pos.le,congrArg (fun t => l*t) e,
      mul_le_mul_of_nonneg_left a pos.le]
  · right;left
    have e : -q*(vector (0,1)).1+(vector (0,1)).2=1 := by
      simp [vector,Model.c,q];nlinarith only [r_sq]
    linarith only [mul_le_mul_of_nonneg_left small pos.le,congrArg (fun t => l*t) e,
      mul_le_mul_of_nonneg_left b pos.le]
  right;right
  have e : (vector (1,-1)).1+q*(vector (1,-1)).2=1 := by
    simp [vector,Model.b,Model.c,q];nlinarith only [r_sq]
  linarith only [mul_le_mul_of_nonneg_left small pos.le,congrArg (fun t => l*t) e,
    mul_le_mul_of_nonneg_left c pos.le]

theorem lattice_outlet (alive : s.Nonempty) (feat : Move F)
    (test : PriceLattice s 1 F) : Outlet s := by
  obtain ⟨j,e,_,same⟩ := feat.frame
  let G (v : V) := reflect e (spin (8-j) v)
  have inv (w : V) : G (F w) = w := by
    unfold G
    rw [same,← spin_sum,Nat.sub_add_cancel (by omega : j≤8),spin_eight,reflect_twice]
  obtain ⟨z,mz,top⟩ := s.exists_max_image (fun t => q*(G t.pt).1+(G t.pt).2) alive
  have iso : Move G := by
    unfold G
    cases e
    · exact spin_move _
    exact mirror_move.comp (spin_move _)
  refine ⟨z,mz,F,feat,?_⟩
  intro x hx apart meet
  obtain ⟨k,hk,fee,i,push⟩ := test x hx z mz apart meet
  rw [one_mul] at fee
  refine ⟨_,push,lattice_direction hk ?_ ?_ ?_⟩
  · have eq := congrArg G push
    rw [inv,iso.sub] at eq
    rw [eq]
    simp only [Prod.fst_sub,Prod.snd_sub]
    linarith only [top _ hx]
  · intro eq
    have f := dist_pos.mpr apart
    rw [dist_comm,Plane.dist_def,← push,feat.norm,N_smul,eq] at f
    simp [vector] at f
  rw [dist_comm,Plane.dist_def,← push,feat.norm,N_smul,abs_of_pos hk] at fee
  exact le_of_mul_le_mul_left (fee.trans_eq (mul_one k).symm) hk

theorem in_grid (p : Layout s A P) (hl : 0<l) (cap : ∀ a ∈ P, a.scale ≤ l)
    (embedded : s ⊆ C.image (framePt b)) (wide : l ≤ b.scale) : Outlet s := by
  have alive : s.Nonempty := card_pos.mp (by obtain ⟨_,size⟩ := p.size;omega)
  apply lattice_outlet alive b.symmetry
  intro x hx z hz _ hit
  have fee := height_bound p hl.le cap x z
  rw [← p.tracks _ hx _ hz] at fee
  obtain ⟨i,_,rfl⟩ := mem_image.mp (embedded hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (embedded hz)
  refine ⟨_,b.pos,by rw [one_mul,hit];exact fee.trans wide,j-i,?_⟩
  simp only [difference,b.symmetry.scalar,b.symmetry.sub,framePt,Block.place,Switch.pt,
    add_sub_add_left_eq_sub,smul_sub]

end Oct.Fill
#print axioms Oct.Fill.lattice_outlet
#print axioms Oct.Fill.in_grid
