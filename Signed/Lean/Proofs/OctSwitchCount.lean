import OctSwitchUpper
import OctImageDecomposition

/-! Exact multiplicity, counting images also among arbitrary connected minimizers. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Switch
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked Motion.PlaneLift Finset Oct.Direct Oct.Images
open scoped Classical

theorem families_eq (k : ℕ) :
    Families (terminals k) = (↑(choices k) : Set (Finset (Finset Plane))) := by
  ext U
  change (∃ A P, Layout (terminals k) A P ∧ siteFamily P = U) ↔ U ∈ choices k
  rw [choices_iff]
  simp only [eq_comm]

theorem exact_count (k : ℕ) :
    Set.ncard {C : Set Plane | ConnectedOpt (terminals k) C} = 2^k := by
  have many : 2 ≤ (terminals k).card := by rw [board_size];omega
  rw [Images.count many (board_exact k),families_eq,Set.ncard_coe_finset,choices_card]

theorem multiplicity (k : ℕ) :
    ∃ s : Finset Plane, s.card = 15*k+11 ∧ Exact s ∧
      Set.ncard {C : Set Plane | ConnectedOpt s C} = 2^k :=
  ⟨_,board_size k,board_exact k,exact_count k⟩

end Oct.Switch
#print axioms Oct.Switch.families_eq
#print axioms Oct.Switch.exact_count
#print axioms Oct.Switch.multiplicity
