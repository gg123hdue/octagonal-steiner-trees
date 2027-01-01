import BridgeStrand
import BridgePolygon
import OctSequence

/-! Cost of a straight drawing including zero arms. This direction
uses the drawing as a competitor and does not presume minimality. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.Motion Oct.Lattice Numbering Finset Filter
open scoped Topology Classical

variable {m j : ℕ} {R L : ℝ}

open Oct.Bridge.Rooted (Strand)

section
variable {M J W : Type} [DecidableEq W] [Finite W] [Fintype M] [Fintype J]
    {U : Mesh W} {p : W → Vec} {home : Option M ≃ Label U.faces}
    {A : Tree M J} {s : ℝ} {d : M ⊕ J → ℝ}

omit [Fintype M] [Fintype J] in
theorem edge_charge (h0 : 0 ≤ s) (h1 : s ≤ 1) (e : M ⊕ J) (nn : 0 ≤ d e) :
    N (A.diff s d e) = d e := by
  have hh : |A.sgn e| = 1 := by
    rw [abs_eq (by norm_num : (0:ℝ)≤1)]
    have g := A.unit e
    apply or_iff_not_imp_left.mpr
    intro h
    apply (mul_eq_zero.mp
      (show (A.sgn e-1)*(A.sgn e - -1)=0 by nlinarith)).resolve_left (sub_ne_zero.mpr h)
      |> sub_eq_zero.mp
  change N ((A.sgn e * d e) • ray s (A.colour e)) = d e
  rw [N_smul,ray_unit h0 h1,abs_mul,hh,abs_of_nonneg nn,one_mul,mul_one]

theorem drawing_cost (D : A.Drawing U home.toEmbedding p 0 s d)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (nn : ∀ e, 0 ≤ d e) :
    cost U.faces univ p ≤ ∑ e, d e := by
  refine A.cost_le D.lift (U.polygon.travel (dev p)) _ ?_ d ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,rfl⟩ := home.surjective i
    exact ⟨_,D.mark b⟩
  · intro e
    obtain ⟨u,b,c,f,g⟩ := D.straight e
    have st : Strand U p (D.lift (A.parent e)) (D.lift (some e)) u := ⟨b,c,f,g⟩
    change U.oct p _ _ ≤ d e
    rw [st.exact_cost,D.developed,D.developed,add_sub_add_left_eq_sub,N_sub_comm,
      A.difference,edge_charge h0 h1 e (nn e)]

end

variable {T U : DiskAt m} {z : ℕ → ShapeAt m m} {l : ℕ → ℝ}
    (a : Sequence R T U z l)

theorem label_total (U : DiskAt m) (many : 1 ≤ m) :
    (univ : Finset (Label U.faces)).card=m := by
  have u : vertices U.faces=univ := eq_univ_iff_forall.mpr U.full
  simp only [card_univ,Label,Fintype.card_coe,u,ListAt,label_count,
    Fintype.card_fin]
  omega

theorem priced_unit (U : DiskAt m) (many : 1 ≤ m) {p : CoordAt m}
    (u : UnitMesh U.faces (dev p)) :
    plain U.faces univ p = (m:ℝ)-1 := by
  have ne : (univ : Finset (Label U.faces)).Nonempty := ⟨U.idx (.inl none),mem_univ _⟩
  have he := Bridge.RealGeometry.polygon_price U.polygon u ne
  rw [label_total U many] at he
  exact he

namespace Sequence
include a

theorem compare (hl : Tendsto l commonLimit (𝓝 L))
    {y : CoordAt m} (vy : Valid U.faces (dev y)) :
    plain U.faces univ y ≤ (((m:ℝ)-1)*L) * cost U.faces univ y := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((hl.const_mul ((m:ℝ)-1)).mul_const (cost U.faces univ y))
  filter_upwards [a.ev] with j step
  obtain ⟨b,g⟩ := step
  have z1 := g.maximum
  unfold MarkedPeak at z1
  have cv : (univ : Finset (Label U.faces)).card ≤ m :=
    (label_total U (by have := b.first.three;omega)).le
  have h := z1.global b.radius b z1.labels U.polygon
    (eq_univ_iff_forall.mpr U.full) cv vy
  rw [g.price,mul_assoc] at h
  exact (bounds U.polygon univ j y).1.trans (le_of_mul_le_mul_left h alpha_pos)

end Sequence
end Oct.Extremal
