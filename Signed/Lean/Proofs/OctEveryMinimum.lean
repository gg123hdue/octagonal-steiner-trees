import OctUnfoldRule
import OctDirectCompact
import OctContinuum

/-! The image of each minimizer on a sharp terminal set. No global
regularity, smoothability of the individual network, or auxiliary
tie-breaking condition is assumed in these statements. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace Oct
open Marked Oct.Lattice Oct.Lattice.Assembly Motion.PlaneLift Direct Finset MeasureTheory
open scoped Classical ENNReal
variable {s : Finset Plane} {K : List (Plane × Plane)} {C : Set Plane}

/-- Unordered edges with multiplicities are determined by a layout.
The comparison with every symmetric toll function also permits zero tolls. -/
theorem every_reduced (two : 2 ≤ s.card) (eq : Exact s) (net : Network s K)
    (price : weight dist K = steiner dist s)
    (nz : ∀ ⦃e⦄, e ∈ K → e.1 ≠ e.2)
    (fork : ∀ x ∈ nodes K, x ∉ s → 3 ≤ (neighbours K x).card) :
    Standard s K :=
  reduced_standard Unfold.full_rule two eq net price nz fork

theorem every_direction (two : 2 ≤ s.card) (eq : Exact s) (net : Network s K)
    (price : weight dist K = steiner dist s) :
    weight chord K = weight dist K ∧
    ∀ x y, (x,y) ∈ K → x ≠ y → ∃ i < 8, y.pt-x.pt = dist x y • compass i :=
  (standard_primary Unfold.full_rule two eq net price).2

/-- Self-loops on isolated, unmarked vertices are ignored. -/
theorem every_drawing (two : 2 ≤ s.card) (eq : Exact s) (net : Network s K)
    (price : weight dist K = steiner dist s) : StandardImage s (drawing K) :=
  primary_drawing Unfold.full_rule two eq net price

theorem every_trace (two : 2 ≤ s.card) (eq : Exact s) (net : Network s K)
    (price : weight dist K = steiner dist s) (nz : ∀ ⦃e⦄, e ∈ K → e.1 ≠ e.2) :
    StandardImage s (Plane.chords.trace K) :=
  primary_trace Unfold.full_rule two eq net price nz

theorem every_compact (two : 2 ≤ s.card) (eq : Exact s) :
    CompactOpt s C ↔ StandardImage s C :=
  compact_iff Unfold.full_rule two eq

theorem finitely_many_compact (two : 2 ≤ s.card) (eq : Exact s) :
    Set.Finite {C : Set Plane | CompactOpt s C} :=
  finite_compact Unfold.full_rule two eq

theorem sharp_image_data (two : 2 ≤ s.card) (conn : IsConnected C) (sub : ↑s ⊆ C)
    (cost : μH[1] C = ENNReal.ofReal (alpha * terminalPrice s)) :
    Exact s ∧ μH[1] C = ENNReal.ofReal (steiner dist s) := by
  have le := (Haus.lower conn sub).trans_eq cost
  have nn := mul_pos alpha_pos ((terminal_positive s).mpr two)
  have eq : steiner dist s = alpha * terminalPrice s :=
    le_antisymm ((ENNReal.ofReal_le_ofReal_iff nn.le).mp le) (Assembly.bound s)
  exact ⟨eq,by rw [eq];exact cost⟩

/-- Equality tested directly on a given compact connected set. -/
theorem compact_sharp_iff (two : 2 ≤ s.card) :
    (IsCompact C ∧ IsConnected C ∧ ↑s ⊆ C ∧
      μH[1] C = ENNReal.ofReal (((7+Real.sqrt 2)/10) * terminalPrice s)) ↔
    ∃ A P, Layout s A P ∧ C = Plane.chords.trace (P.flatMap Block.rods) := by
  constructor
  · rintro ⟨cp,c,sub,cost⟩
    obtain ⟨eq,opt⟩ := sharp_image_data two c sub cost
    exact (every_compact two eq).mp ⟨cp,c,sub,opt⟩
  · intro img
    obtain ⟨cp,c,sub,cost⟩ := StandardImage.optimal img
    obtain ⟨A,P,h,_⟩ := img
    have eq : Exact s := Built.sufficient ⟨A,P,h⟩
    rw [eq] at cost
    exact ⟨cp,c,sub,cost⟩

end Oct

#print axioms Oct.every_reduced
#print axioms Oct.every_direction
#print axioms Oct.every_drawing
#print axioms Oct.every_trace
#print axioms Oct.every_compact
#print axioms Oct.finitely_many_compact
#print axioms Oct.compact_sharp_iff
