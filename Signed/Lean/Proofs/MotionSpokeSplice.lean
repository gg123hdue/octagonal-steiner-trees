import MotionSpokeBend
import MotionSpokePass
import MotionSpokeCertificate

/-! Splicing two lower envelopes across a strict separator.
The topology of the crossing is fixed before the coordinates vary.
The strict sign on a *single* spoke suffices for every nearby route
and for every point on that spoke, including both endpoints. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Filter
open scoped Topology
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] [Fintype V] {T : Mesh V} {p : V → XY}
    {a b z y r : V} {π σ : Form} {W : Pay V}

theorem splice (o : Order T z) (edge : T.shares z r)
    (side : (σ-π) (p r - p z) < 0) (hi : o.cut r b < 0)
    (lo : ∀ i : V, T.between 0 p (T.atLabel i) (T.atLabel b) (T.atLabel a) → 0 < o.cut r i)
    (norm : Norming π (p z - p a)) (tail : Envelope T p z b σ W) :
    Envelope T p a b π (segment π a z + W) := by
  have ne : z ≠ r := fun eq => by simp [eq] at side
  have cont : Continuous (fun q : V → XY => (σ-π) (q r - q z)) :=
    (σ-π).continuous_of_finiteDimensional.comp ((continuous_apply r).sub (continuous_apply z))
  have near : ∀ᶠ q in 𝓝 p, (σ-π) (q r - q z) < 0 := cont.continuousAt.eventually
    (gt_mem_nhds side)
  filter_upwards [near,tail] with q negative after
  intro i earlier f fi x hx
  obtain ⟨u,supp,e⟩ := o.pass edge (lo i earlier) hi fi hx q
  obtain ⟨g,gz,gr⟩ := edge
  have ds : (σ-π) (T.coords q u - q z) ≤ 0 := by
    change (σ-π) (vec q z u) ≤ 0
    rw [supported_vec ne supp,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Mesh.nn u r) negative.le
  have old := after z (earlier_self T p z b) g gz u (Mesh.supported_panel supp gz gr)
  have fee := lower norm q x u
  rw [LinearMap.sub_apply] at ds
  rw [LinearMap.add_apply,segment_apply]
  simp only [map_sub] at old fee ds ⊢
  linarith only [old,fee,ds,e]

theorem extend (hp : Positive T.faces (Mesh.placement p))
    (az : a ≠ z) (jump : T.between 0 p (T.atLabel a) (T.atLabel b) (T.atLabel z))
    (line : Direct p (T.atLabel a) (T.atLabel z))
    (tail : Certificate T p z b y σ W) :
    ∃ π W, Certificate T p a b z π W := by
  rcases (tail.norm.le (p z - p a)).eq_or_lt with eq|lt
  · exact ⟨σ,_,prepend az jump line ⟨tail.norm.le,eq⟩ tail.value (keep hp jump tail.envelope)⟩
  obtain ⟨π,norm⟩ := support (p z - p a)
  have first : 0 < (σ-π) (p a - p z) := by
    rw [← neg_sub (p z) (p a),map_neg,LinearMap.sub_apply,norm.exact]
    exact neg_pos.mpr (sub_neg.mpr lt)
  have next : 0 ≤ (σ-π) (p y - p z) := by
    rw [LinearMap.sub_apply,tail.norm.exact]
    exact sub_nonneg.mpr (norm.le _)
  obtain ⟨o,r,edge,side,hi,lo⟩ :=
    bend hp az tail.diff jump tail.first line tail.line first next
  exact ⟨π,_,prepend az jump line norm tail.value (splice o edge side hi lo norm tail.envelope)⟩

end Oct.Motion.Spoke
