import OctImageClip

/-! No sharp set on fewer than eleven sites can split into two
nontrivial connected pieces at one required mark. No degree count or
assumption on the combinatorial representation of the pieces is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace Oct.Images
open Oct.Marked Oct.Lattice Oct.Lattice.Assembly Oct.Direct Finset
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s t l r : Finset Plane} {A B : Assembly.Matrix} {P Q : List Block}
    {a b : Block} {v x y : Plane} {K L : Net} {C U W : Set Plane}

open MeasureTheory Oct.Motion.PlaneLift
open scoped ENNReal

theorem cost_split (conn : IsPreconnected (U ∪ W)) (cu : IsClosed U) (cw : IsClosed W)
    (joint : U ∩ W = {v}) (cost : μH[1] (U ∪ W) = ENNReal.ofReal (steiner dist s))
    (left : ↑l ⊆ U) (right : ↑r ⊆ W) :
    steiner dist l + steiner dist r ≤ steiner dist s := by
  have lc := piece_conn conn cu cw joint
  have rc := piece_conn (U:=W) (W:=U) (by rw [Set.union_comm];exact conn)
    cw cu ((Set.inter_comm W U).trans joint)
  have sums := measure_union_add_inter (μ:=μH[1]) U cw.measurableSet
  let : NullSingletonClass (μH[1] : Measure Plane) :=
    Measure.nullSingletonClass_hausdorff Plane zero_lt_one
  rw [joint,measure_singleton,add_zero,cost] at sums
  apply (ENNReal.ofReal_le_ofReal_iff (steiner_nn s)).mp
  rw [ENNReal.ofReal_add (steiner_nn l) (steiner_nn r),sums]
  exact add_le_add (Haus.lower lc left) (Haus.lower rc right)

theorem force_both (d : Divide s l r v) (eq : Exact s)
    (bound0 : steiner dist l + steiner dist r ≤ steiner dist s) :
    Exact l ∧ Exact r ∧ 11 ≤ s.card := by
  have slack := mul_le_mul_of_nonneg_left d.subadditive alpha_pos.le
  rw [eq] at bound0
  rw [mul_add] at slack
  have a : Exact l := by unfold Exact;linarith [Assembly.bound l,Assembly.bound r]
  have b : Exact r := by unfold Exact;linarith [Assembly.bound l,Assembly.bound r]
  exact ⟨a,b,by have := d.sizes; have := a.many d.left; have := b.many d.right; omega⟩

theorem indivisible (eq : Exact s) (few : s.card ≤ 10)
    (conn : IsPreconnected (U ∪ W)) (cu : IsClosed U) (cw : IsClosed W)
    (joint : U ∩ W = {v}) (cost : μH[1] (U ∪ W) = ENNReal.ofReal (steiner dist s))
    (sub : ↑s ⊆ U ∪ W) (mark : v ∈ s) : ↑s ⊆ U ∨ ↑s ⊆ W := by
  by_contra! bad
  obtain ⟨x,hx,xu⟩ := Set.not_subset.mp bad.1
  obtain ⟨y,hy,yw⟩ := Set.not_subset.mp bad.2
  let l := s.filter (· ∈ U)
  let r := s.filter (· ∈ W)
  have both : v ∈ U ∩ W := by rw [joint];simp
  have d : Divide s l r v := by
    constructor
    · ext z
      simp only [l,r,mem_filter,mem_union]
      exact ⟨fun h => h.elim And.left And.left,
        fun a => (sub a).imp (And.intro a) (And.intro a)⟩
    · ext z
      simp only [mem_inter,mem_singleton,l,r,mem_filter]
      constructor
      · rintro ⟨⟨_,a⟩,⟨_,b⟩⟩
        exact Set.mem_singleton_iff.mp (joint ▸ (show z ∈ U ∩ W from ⟨a,b⟩))
      · rintro rfl
        exact ⟨⟨mark,both.1⟩,mark,both.2⟩
    · exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hy,(sub hy).resolve_right yw⟩,v,
        mem_filter.mpr ⟨mark,both.1⟩,fun e => yw (e.symm ▸ both.2)⟩
    · exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,(sub hx).resolve_left xu⟩,v,
        mem_filter.mpr ⟨mark,both.2⟩,fun e => xu (e.symm ▸ both.1)⟩
  have bill := cost_split (l:=l) (r:=r) conn cu cw joint cost
    (fun _ m => (mem_filter.mp m).2) (fun _ m => (mem_filter.mp m).2)
  have many := (force_both d eq bill).2.2
  omega

end Oct.Images

#print axioms Oct.Images.indivisible
