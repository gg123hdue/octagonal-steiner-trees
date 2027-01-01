import OctInner
import MotionNormalize
import MotionLimit
/-! The outer comparison sequence. We freeze the pair of triangulations,
take a common limit of all coordinates, and recover a positive common
edge length from one face. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.Motion Oct.Lattice Numbering Finset Filter
open scoped Topology Classical

variable {m j : ℕ} {R L : ℝ}

abbrev DiskAt (m : ℕ) := Mesh (ListAt m m)
abbrev CoordAt (m : ℕ) := ListAt m m → Vec

theorem finite_mesh {V : Type} [DecidableEq V] [Finite V] : Finite (Mesh V) := by
  apply Finite.of_injective Mesh.faces
  rintro ⟨x,_,_⟩ ⟨y,_,_⟩ (e : x=y)
  subst y
  rfl

variable {T U : DiskAt m}

theorem Sharp.size {z : ShapeAt m m} {l : ℝ} (h : Sharp j R T U z l) :
    ‖z.p‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have w := h.maximum
  unfold MarkedPeak at w
  have h1 : T.idx i ∈ Index.tags T := by rw [h.all_marks];exact mem_univ _
  have he := radius T.polygon z.p h1 w.root
  rw [w.origin,dist_zero_right,w.unit] at he
  exact he

structure Sequence (R : ℝ) (T U : DiskAt m) (z : ℕ → ShapeAt m m) (l : ℕ → ℝ) : Prop where
  large : 1 < R
  ev : ∀ᶠ j in commonLimit, Minimal m j R m ∧ Sharp j R T U (z j) (l j)

namespace Sequence
theorem extract (l : Least m) (survive : Arbor.Survive) :
    ∃ (R : ℝ) (T U : DiskAt m) (z : ℕ → ShapeAt m m) (w : ℕ → ℝ), Sequence R T U z w := by
  have : Finite (DiskAt m) := finite_mesh
  obtain ⟨R,hr,h⟩ := unit_sequence l (Arbor.selection survive l)
  have first := h.filter_mono along_le
  obtain ⟨T,ht⟩ := select_finite (first.mono fun _ e => e.2)
  obtain ⟨U,hu⟩ := select_finite ht
  obtain ⟨_,z,_,_⟩ := hu.exists
  have : Nonempty (ShapeAt m m) := ⟨z⟩
  obtain ⟨p,hp⟩ := Select.along_witness hu
  obtain ⟨w,hw⟩ := Select.along_witness hp
  exact ⟨R,T,U,p,w,hr,(first.and hw).mono fun _ q => ⟨q.1.1,q.2⟩⟩

variable {z : ℕ → ShapeAt m m} {l : ℕ → ℝ}
    (a : Sequence R T U z l)
include a

theorem compact : ∃ (p : CoordAt m) (L : ℝ),
    Tendsto (fun j => (z j).p) commonLimit (𝓝 p) ∧ Tendsto l commonLimit (𝓝 L) := by
  obtain ⟨p,hp⟩ := bounded_limit (a:=fun j => (z j).p) (a.ev.mono fun _ h => h.2.size)
  obtain ⟨v,hv,_⟩ := mem_vertices.mp (U.full (Sum.inl none))
  obtain ⟨i,b,c,ne,_,_,eq⟩ := card_eq_three.mp (U.polygon.card _ hv)
  have adj : U.shares i b := ⟨⟨v,hv⟩,by simp [eq],by simp [eq]⟩
  refine ⟨p,N (p i - p b),hp,?_⟩
  have e := Select.smooth_limit along_id
    ((tendsto_pi_nhds.mp hp i).sub (tendsto_pi_nhds.mp hp b))
  exact e.congr' (a.ev.mono fun j h => h.2.cells i b ne adj)

theorem bound (hl : Tendsto l commonLimit (𝓝 L)) :
    1 < alpha * (((m:ℝ)-1)*L) :=
  a.large.trans_le (ge_of_tendsto ((hl.const_mul ((m:ℝ)-1)).const_mul alpha)
    (a.ev.mono fun _ h => h.2.gap.le))

theorem pos (hl : Tendsto l commonLimit (𝓝 L)) : 0 < L := by
  have v := zero_lt_one.trans (a.bound hl)
  rw [← mul_assoc] at v
  obtain ⟨j,h,_⟩ := a.ev.exists
  have g : (1:ℝ)<m := by exact_mod_cast (show 1<m by have := h.first.three;omega)
  exact pos_of_mul_pos_right v (mul_nonneg alpha_pos.le (sub_nonneg.mpr g.le))

end Sequence
end Oct.Extremal
