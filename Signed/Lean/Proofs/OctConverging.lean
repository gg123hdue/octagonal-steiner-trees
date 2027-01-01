import OctMatch
import OctSequence
/-! Select a limit at the first cardinality with no uniform gap. The
scaling factors only approach the critical threshold. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Margin
open Oct.Marked Oct.MST Oct.Smooth Oct.Motion
open Oct.Extremal Oct.Extremal.Numbering Finset Filter
open scoped Classical Topology

variable {V : Type} [DecidableEq V] {D B : Complex V} {s t : Finset (Label D)}
  {x : V → Vec} {m k j : ℕ} {R : ℝ}


variable {T U : DiskAt m} {z : ℕ → ShapeAt m m} {l : ℕ → ℝ} {L : ℝ}

structure Converging (T U : DiskAt m) (z : ℕ → ShapeAt m m) (l : ℕ → ℝ) : Prop where
  base : First m
  ev : ∀ᶠ j in commonLimit, Sharp j (target j) T U (z j) (l j)

namespace Converging
theorem extract (b : First m) :
    ∃ (T U : DiskAt m) (z : ℕ → ShapeAt m m) (w : ℕ → ℝ), Converging T U z w := by
  have : Finite (DiskAt m) := finite_mesh
  have h : ∀ᶠ j in commonLimit,
      ∃ (T U : DiskAt m) (z : ShapeAt m m) (l : ℝ), Sharp j (target j) T U z l := by
    filter_upwards [b.attempt.filter_mono along_le] with j hj
    obtain ⟨k,a⟩ := hj
    exact a.sharp
  obtain ⟨T,ht⟩ := select_finite h
  obtain ⟨U,hu⟩ := select_finite ht
  obtain ⟨_,z,_,_⟩ := hu.exists
  have : Nonempty (ShapeAt m m) := ⟨z⟩
  obtain ⟨p,hp⟩ := Select.along_witness hu
  obtain ⟨w,hw⟩ := Select.along_witness hp
  exact ⟨T,U,p,w,b,hw⟩

variable (a : Converging T U z l)
include a

theorem compact : ∃ (p : CoordAt m) (L : ℝ),
    Tendsto (fun j => (z j).p) commonLimit (𝓝 p) ∧ Tendsto l commonLimit (𝓝 L) := by
  obtain ⟨p,hp⟩ := bounded_limit (a:=fun j => (z j).p) (a.ev.mono fun _ h => h.size)
  obtain ⟨v,hv,_⟩ := mem_vertices.mp (U.full (Sum.inl none))
  obtain ⟨i,b,c,ne,_,_,eq⟩ := card_eq_three.mp (U.polygon.card _ hv)
  have adj : U.shares i b := ⟨⟨v,hv⟩,by simp [eq],by simp [eq]⟩
  refine ⟨p,Lattice.N (p i - p b),hp,?_⟩
  have e := Select.smooth_limit along_id
    ((tendsto_pi_nhds.mp hp i).sub (tendsto_pi_nhds.mp hp b))
  exact e.congr' (a.ev.mono fun j h => h.cells i b ne adj)


theorem bound (hl : Tendsto l commonLimit (𝓝 L)) :
    1 ≤ alpha * (((m:ℝ)-1)*L) :=
  le_of_tendsto_of_tendsto (target_limit.mono_left along_le)
    ((hl.const_mul ((m:ℝ)-1)).const_mul alpha) (a.ev.mono fun _ h => h.gap.le)

theorem pos (hl : Tendsto l commonLimit (𝓝 L)) : 0 < L := by
  have v := zero_lt_one.trans_le (a.bound hl)
  rw [← mul_assoc] at v
  have g : (1:ℝ)<m := by exact_mod_cast (show 1<m by have := a.base.three;omega)
  exact pos_of_mul_pos_right v (mul_nonneg alpha_pos.le (sub_nonneg.mpr g.le))

end Converging
end Oct.Margin
