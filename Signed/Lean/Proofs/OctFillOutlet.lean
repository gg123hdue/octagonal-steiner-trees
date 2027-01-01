import OctGridEqual

/-! The attachment only needs one of three adjacent facet certificates
for each tight old pair at the chosen terminal. Other pairs have slack. -/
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

/-- The relative displacement uses one of the three model supports. -/
def Triple (d : V) : Prop :=
  N d = q*d.1+d.2 ∨ N d = -q*d.1+d.2 ∨ N d = d.1+q*d.2

/-- Only pairs tight for the actual path bottleneck enter the test. -/
def Outlet (s : Finset Plane) : Prop :=
  ∃ z ∈ s, ∃ F : V → V, Move F ∧ ∀ x ∈ s, x ≠ z →
    dist x z = level s x z → ∃ d, F d=z.pt-x.pt ∧ Triple d

private theorem adding (h : Triple d) (n : 0 ≤ k) (v : Grid) (hi : 0 ≤ v.1) (hj : 0 ≤ v.2) :
    N d ≤ N (d+k • cw (vector v)) := by
  obtain ⟨a,b,c⟩ := cw_positive v hi hj
  obtain ⟨i,j,l⟩ := support_floor (d+k • cw (vector v))
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at i j l
  rcases h with h|h|h <;> linarith only [h,i,j,l,mul_nonneg n a,mul_nonneg n b,mul_nonneg n c]

theorem reserve (s : Finset Plane) (z : Plane) (fee : Plane → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, x ≠ z → δ ≤ dist x z ∧
      (dist x z ≤ fee x ∨ fee x+δ ≤ dist x z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert w u _ ih =>
    obtain ⟨δ,hδ,sl⟩ := ih
    by_cases same : w=z
    · exact ⟨δ,hδ,fun x mx ne => sl x ((mem_insert.mp mx).resolve_left (same ▸ ne)) ne⟩
    let a := min δ (dist w z)
    have ha : 0 < a := lt_min hδ (dist_pos.mpr same)
    obtain ⟨d,pos,sub,bound⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ a ∧
        (dist w z ≤ fee w ∨ fee w+d ≤ dist w z) := by
      rcases le_or_gt (dist w z) (fee w) with low|high
      · exact ⟨a,ha,le_rfl,.inl low⟩
      refine ⟨_,lt_min ha (sub_pos.mpr high),min_le_left ..,.inr ?_⟩
      linarith only [min_le_right a (dist w z-fee w)]
    refine ⟨d,pos,?_⟩
    intro x hx ne
    rcases mem_insert.mp hx with rfl|m
    · exact ⟨sub.trans (min_le_right ..),bound⟩
    obtain ⟨g,j⟩ := sl x m ne
    have leδ := sub.trans (min_le_left ..)
    exact ⟨leδ.trans g,j.imp_right fun h => (add_le_add_right leδ _).trans h⟩

def sprout (z : Plane) (F : V → V) (h : Move F) (k : ℝ) (hk : 0 < k) : Block :=
  ⟨z.pt,k,hk,_,h.comp cw_move⟩

theorem origin (z : Plane) (h : Move F) (hk : 0 < k) :
    framePt (sprout z F h k hk) (0,0) = z := by
  apply Plane.ext
  simp [sprout,framePt,Block.place,Switch.pt,vector,cw,show F (0,0)=0 from h.zero_eq]

theorem near_tip (z : Plane) (h : Move F) (hk : 0 < k) (i : Grid) :
    dist z (framePt (sprout z F h k hk) i) = k*N (vector i) := by
  rw [dist_comm,Plane.dist_def]
  change N (z.pt+k • F (cw (vector i))-z.pt) = _
  rw [add_sub_cancel_left,N_smul,abs_of_pos hk,h.norm,cw_move.norm]

theorem clear (h : Move F) (hk : 0<k) {v : Grid} (hi : 0 ≤ v.1) (hj : 0 ≤ v.2)
    (contact : dist x z = l → ∃ d, F d=z.pt-x.pt ∧ Triple d) (price : l ≤ dist x z)
    (margin : dist x z ≤ l ∨ l+dist z (framePt (sprout z F h k hk) v) ≤ dist x z) :
    l ≤ dist x (framePt (sprout z F h k hk) v) := by
  rcases margin with tight|away
  · obtain ⟨d,eq,g⟩ := contact (tight.antisymm price)
    rw [dist_comm x z,Plane.dist_def,← eq,h.norm] at price
    rw [dist_comm,Plane.dist_def]
    change l ≤ N (z.pt+k • F (cw (vector v))-x.pt)
    rw [add_sub_right_comm,← eq,← h.scalar,← h.add_eq,h.norm]
    exact price.trans (adding g hk.le _ hi hj)
  linarith only [away,dist_triangle_right x z (framePt (sprout z F h k hk) v)]

end Oct.Fill
#print axioms Oct.Fill.clear
#print axioms Oct.Fill.reserve
