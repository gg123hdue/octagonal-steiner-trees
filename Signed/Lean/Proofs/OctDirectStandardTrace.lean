import OctDirectStandard
import OctHausSegment

/-! Positive-edge trace ignores isolated zero-cost loops. Suppression
preserves it because equality of both costs forces incidence on a chord. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Oct.Direct
open Oct.Lattice Oct.Lattice.Assembly Oct.Marked
open scoped Classical
local notation "Net" => List (Plane × Plane)
variable {s : Finset Plane} {K L : Net} {x y z : Plane}

def wire (x y : Plane) : Set Plane := {w | x ≠ y ∧ w ∈ Plane.chords.join x y}
def drawing (K : Net) : Set Plane := {z | ∃ e ∈ K, z ∈ wire e.1 e.2}

theorem drawing_cons (e : Plane × Plane) (K : Net) :
    drawing (e::K) = wire e.1 e.2 ∪ drawing K := by
  ext z
  simp [drawing]

theorem drawing_perm (pm : K.Perm L) : drawing K = drawing L := by
  ext z
  simp only [drawing,Set.mem_ofPred_eq,pm.mem_iff]

theorem drawing_trace (h : ∀ ⦃e⦄, e ∈ K → e.1 ≠ e.2) : drawing K = Plane.chords.trace K := by
  ext z
  constructor
  · rintro ⟨e,k,_,m⟩
    exact ⟨_,k,m⟩
  rintro ⟨e,k,m⟩
  exact ⟨_,k,h k,m⟩

theorem wire_rev (x y : Plane) : wire x y = wire y x := by
  have inc (i j : Plane) : wire i j ⊆ wire j i := by
    rintro z ⟨ne,t,⟨lo,hi⟩,rfl⟩
    refine ⟨ne.symm,1-t,⟨by linarith,by linarith⟩,?_⟩
    apply Plane.ext
    change j.pt + (1-t) • (i.pt-j.pt) = i.pt + t • (j.pt-i.pt)
    module
  exact Set.Subset.antisymm (inc x y) (inc y x)

theorem wire_inc {e : Plane × Plane} (a : inc x e) :
    wire e.1 e.2 = wire (other x e) x := by
  unfold other
  split
  · rename_i k
    rw [k,wire_rev]
  rw [a.resolve_left (by assumption)]

private theorem cut_left {t : ℝ} (h : y.pt-x.pt = t • (z.pt-x.pt)) :
    ∀ w : ℝ, Plane.segmentMap x y w = Plane.segmentMap x z (w*t) := by
  intro w
  apply Plane.ext
  simp only [Plane.segmentMap,h,mul_smul]

theorem wire_cut (xy : x ≠ y) (yz : y ≠ z)
    (tri : dist x z = dist x y + dist y z) (eq : chord x z = dist x z) :
    wire x y ∪ wire y z = wire x z := by
  have xz : x ≠ z := dist_pos.mp (tri.symm ▸ add_pos (dist_pos.mpr xy) (dist_pos.mpr yz))
  obtain ⟨_,_,t,l,u,h⟩ := chord_between tri eq
  have pos : 0 < t := l.lt_of_ne (by
    intro e
    rw [← e,zero_smul] at h
    exact xy (Plane.ext (sub_eq_zero.mp h).symm))
  have lt : t < 1 := u.lt_of_ne (by
    intro e
    rw [e,one_smul] at h
    exact yz (Plane.ext (sub_left_injective h)))
  have right (w : ℝ) : Plane.segmentMap y z w = Plane.segmentMap x z (t + w*(1-t)) := by
    apply Plane.ext
    change y.pt+w • (z.pt-y.pt) = x.pt+(t+w*(1-t)) • (z.pt-x.pt)
    have k := sub_eq_iff_eq_add.mp h
    rw [k]
    module
  ext p
  simp only [wire,Set.mem_union,Set.mem_ofPred_eq,and_iff_right xy,and_iff_right yz,and_iff_right xz]
  constructor
  · rintro (⟨v,⟨m,n⟩,rfl⟩|⟨v,⟨m,n⟩,rfl⟩)
    · exact ⟨v*t,⟨mul_nonneg m l,(mul_le_mul_of_nonneg_right n l).trans (by rw [one_mul];exact u)⟩,(cut_left h v).symm⟩
    exact ⟨t+v*(1-t),⟨add_nonneg l (mul_nonneg m (sub_nonneg.mpr u)),
      by linarith [mul_le_mul_of_nonneg_right n (sub_nonneg.mpr u)]⟩,(right v).symm⟩
  rintro ⟨v,⟨m,n⟩,rfl⟩
  rcases le_total v t with b|b
  · exact .inl ⟨v/t,⟨div_nonneg m l,(div_le_one pos).mpr b⟩,
      by rw [cut_left h,div_mul_cancel₀ _ pos.ne']⟩
  have d := sub_pos.mpr lt
  exact .inr ⟨(v-t)/(1-t),⟨div_nonneg (sub_nonneg.mpr b) d.le,
    (div_le_one d).mpr (by linarith)⟩,by rw [right,div_mul_cancel₀ _ d.ne',add_sub_cancel]⟩

theorem Standard.drawing_eq (h : Standard s K) :
    ∃ A P, Layout s A P ∧ drawing K = drawing (P.flatMap Block.rods) := by
  obtain ⟨A,P,u,w⟩ := h
  refine ⟨A,P,u,?_⟩
  ext p
  let d : Plane → Plane → ℝ := fun i j => if p ∈ wire i j then 1 else 0
  have sym : ∀ i j, d i j = d j i := fun i j => by unfold d;rw [wire_rev]
  have present (W : Net) : p ∈ drawing W ↔ 0 < weight d W := by
    induction W with
    | nil => simp [drawing,weight]
    | cons e W ih =>
      rw [drawing_cons,Set.mem_union,ih,weight_cons]
      unfold d
      split
      · rename_i a
        have nn : 0 ≤ weight (fun i j => if p ∈ wire i j then 1 else 0) W := by
          unfold weight;apply List.sum_nonneg
          intro x hx
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
          dsimp only
          split <;> norm_num
        exact iff_of_true (.inl a) (by linarith)
      rename_i a
      simp [a]
  rw [present,present,w _ sym]

end Oct.Direct
