import MarkedCompact
import MarkedPolygon
import OctPlane
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Normed.Module.Basic

/-!
The abstract barycentric realization of a disk is independent of placement.
All distances in this module use the actual octagonal plane.
-/

set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Oct.Lattice

variable {V : Type*} [DecidableEq V]

def simplex (a : Finset V) : Set (V → ℝ) :=
  { w | (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ a → w i = 0) ∧ ∑ i ∈ a, w i = 1 }

def realization (D : Complex V) : Set (V → ℝ) :=
  { w | ∃ a ∈ D, w ∈ simplex a }

abbrev Point (D : Complex V) := ↥(realization D)
abbrev Label (D : Complex V) := ↥(vertices D)
abbrev Face (D : Complex V) := ↥D

def panel (D : Complex V) (t : Face D) : Set (Point D) :=
  { w | w.val ∈ simplex t.val }

def evaluate (p : V → Plane) (a : Finset V) (w : V → ℝ) : Plane :=
  ⟨∑ i ∈ a, w i • (p i).pt⟩

def develop (D : Complex V) (p : V → Plane) (x : Point D) :=
  evaluate p (vertices D) x.val

def pathDist (D : Complex V) (p : V → Plane) := intrinsic (panel D) (develop D p)

def dirac (v i : V) : ℝ := if i=v then 1 else 0

variable {D : Complex V} {a b : Finset V} {p : V → Plane} {w : V → ℝ}

theorem dirac_mem {v : V} (hv : v ∈ a) : dirac v ∈ simplex a := by
  refine ⟨fun i => ?_,fun i hi => ?_,?_⟩
  · unfold dirac
    split <;> simp
  · have h : i ≠ v := fun eq => hi (eq.symm ▸ hv)
    simp [dirac,h]
  · simp [dirac,hv]

def asPoint (D : Complex V) (v : Label D) : Point D :=
  ⟨dirac v.val,by
    obtain ⟨a,ha,hv⟩ := mem_vertices.mp v.property
    exact ⟨a,ha,dirac_mem hv⟩⟩

@[simp] theorem vertex_eval (p : V → Plane) {v : V} (hv : v ∈ a) :
    evaluate p a (dirac v) = p v := by
  apply Plane.ext
  simp [evaluate,dirac,ite_smul,hv]

@[simp] theorem develop_vertex (p : V → Plane) (v : Label D) :
    develop D p (asPoint D v) = p v :=
  vertex_eval p v.property

omit [DecidableEq V] in
theorem simplex_subset (h : a ⊆ b) (u : w ∈ simplex a) : w ∈ simplex b :=
  ⟨u.1,fun i hi => u.2.1 i (fun hi' => hi (h hi')),
    (Finset.sum_subset h (fun i _ hi => u.2.1 i hi)).symm.trans u.2.2⟩

theorem in_vertices (h : a ∈ D) : a ⊆ vertices D :=
  fun _ hi => mem_vertices.mpr ⟨a,h,hi⟩

theorem simplex_point (x : Point D) : x.val ∈ simplex (vertices D) := by
  obtain ⟨a,ha,u⟩ := x.property
  exact simplex_subset (in_vertices ha) u

omit [DecidableEq V] in
theorem evaluate_subset (p : V → Plane) (h : a ⊆ b) (u : w ∈ simplex a) :
    evaluate p a w = evaluate p b w := by
  apply Plane.ext
  exact Finset.sum_subset h fun i _ hi => by rw [u.2.1 i hi, zero_smul]

omit [DecidableEq V] in
theorem closed_simplex (a : Finset V) : IsClosed (simplex a) := by
  have hc : IsClosed {w : V → ℝ | ∀ i, 0 ≤ w i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hz : IsClosed {w : V → ℝ | ∀ i, i ∉ a → w i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  have hs : Continuous (fun w : V → ℝ => ∑ i ∈ a, w i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact hc.inter (hz.inter (isClosed_eq hs continuous_const))

omit [DecidableEq V] in
theorem compact_simplex (a : Finset V) : IsCompact (simplex a) := by
  have c : IsCompact {w : V → ℝ | ∀ i, w i ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply c.of_isClosed_subset (closed_simplex a)
  intro w hw i
  refine ⟨hw.1 i,?_⟩
  by_cases hi : i ∈ a
  · exact (Finset.single_le_sum (fun j _ => hw.1 j) hi).trans_eq hw.2.2
  · rw [hw.2.1 i hi]
    exact zero_le_one

omit [DecidableEq V] in
theorem compact_realization (D : Complex V) : IsCompact (realization D) := by
  have h : realization D = ⋃ t : Face D, simplex t.val := by
    ext w
    simp [realization,Face]
  rw [h]
  exact isCompact_iUnion fun _ => compact_simplex _

omit [DecidableEq V] in
instance compactPoint (D : Complex V) : CompactSpace (Point D) :=
  isCompact_iff_compactSpace.mp (compact_realization D)

omit [DecidableEq V] in
theorem closed_panel (t : Face D) : IsClosed (panel D t) :=
  (closed_simplex t.val).preimage continuous_subtypeVal

omit [DecidableEq V] in
theorem panel_cover (x : Point D) : ∃ t, x ∈ panel D t := by
  obtain ⟨a,ha,h⟩ := x.property
  exact ⟨⟨a,ha⟩,h⟩

theorem continuous_plane_mk : Continuous Plane.mk := by
  rw [Metric.continuous_iff]
  intro x ε he
  refine ⟨ε/2,by linarith,?_⟩
  intro y h
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h
  rw [Plane.dist_def]
  change N (y.1-x.1,y.2-x.2) < ε
  rw [N_as_max]
  have b := max_lt_iff.mp h
  exact max_lt
    (by change |y.1-x.1|+q*|y.2-x.2| < ε
        linarith [b.1,b.2,mul_le_mul_of_nonneg_right q_lt.le (abs_nonneg (y.2-x.2))])
    (by change q*|y.1-x.1|+|y.2-x.2| < ε
        linarith [b.1,b.2,mul_le_mul_of_nonneg_right q_lt.le (abs_nonneg (y.1-x.1))])

omit [DecidableEq V] in
theorem continuous_evaluate (p : V → Plane) (a : Finset V) :
    Continuous (evaluate p a) := by
  apply continuous_plane_mk.comp
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem continuous_develop (D : Complex V) (p : V → Plane) : Continuous (develop D p) :=
  (continuous_evaluate p (vertices D)).comp continuous_subtypeVal

theorem oct_sum_le (a : Finset V) (f : V → ℝ × ℝ) :
    N (∑ i ∈ a, f i) ≤ ∑ i ∈ a, N (f i) := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (N_add_le _ _).trans (add_le_add le_rfl ih)

/-- The same barycentric coordinates move by at most the largest label motion. -/
theorem develop_motion {p' : V → Plane} {ε : ℝ}
    (he : ∀ i ∈ vertices D, dist (p i) (p' i) ≤ ε) (x : Point D) :
    dist (develop D p x) (develop D p' x) ≤ ε := by
  have hw := simplex_point x
  rw [Plane.dist_def]
  dsimp only [develop,evaluate]
  rw [← Finset.sum_sub_distrib]
  apply le_trans (oct_sum_le _ _)
  calc
    _ ≤ ∑ i ∈ vertices D, x.val i * ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← smul_sub, N_smul, abs_of_nonneg (hw.1 i)]
      exact mul_le_mul_of_nonneg_left (he i hi) (hw.1 i)
    _ = ε := by rw [← Finset.sum_mul,hw.2.2,one_mul]

end Oct.Marked
