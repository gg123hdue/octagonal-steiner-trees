import OctContinuity
/-! Formal reduction of the marked octagonal problem. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical


variable {V : Type*} [DecidableEq V] {D : Complex V} {s t : Finset (Label D)}
  {x y : V → Vec} {a : ℝ}

theorem nonneg (h : Polygon D) (s : Finset (Label D)) (x : V → Vec) :
    0 ≤ cost D s x := by
  obtain ⟨K,_,e,_⟩ := h.steiner_min (dev x) (s.image (asPoint D))
  exact ((h.travel _).nonneg K).trans e.le

theorem monotone (h : Polygon D) (x : V → Vec) (ht : t ⊆ s) :
    cost D t x ≤ cost D s x := by
  obtain ⟨K,c,e,_⟩ := h.steiner_min (dev x) (s.image (asPoint D))
  refine le_trans (steiner_le (h.travel _) ?_) e.le
  exact fun i hi j hj => c i (image_mono (asPoint D) ht hi) j (image_mono (asPoint D) ht hj)

theorem scaled_weight {Y : Type*} {d e : Y → Y → ℝ} (K : List (Y × Y))
    (le : ∀ i j, e i j ≤ a * d i j) : weight e K ≤ a * weight d K := by
  induction K with
  | nil => simp [weight]
  | cons x K ih =>
    simp only [weight,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (le _ _) ih

def Dilate (a : ℝ) (x y : V → Vec) := ∃ b : Vec, ∀ i, y i = a • (x i - b)


namespace Dilate
omit [DecidableEq V] in
theorem rev (g : Dilate a x y) (ha : 0 < a) : Dilate a⁻¹ y x := by
  obtain ⟨b,e⟩ := g
  refine ⟨a • (-b),fun i => ?_⟩
  rw [e,← smul_sub,sub_neg_eq_add,sub_add_cancel,inv_smul_smul₀ ha.ne']

theorem valid (g : Dilate a x y) (r : Valid D (dev x)) : Valid D (dev y) := by
  obtain ⟨b,e⟩ := g
  obtain ⟨O,ho⟩ := r
  refine ⟨O,⟨fun t ht => ?_,ho.separate⟩⟩
  obtain ⟨i,j,k,ht',oe,hpos⟩ := ho.order t ht
  refine ⟨i,j,k,ht',oe,?_⟩
  have eq : turn (dev y i) (dev y j) (dev y k) =
      a^2 * turn (dev x i) (dev x j) (dev x k) := by
    simp [turn,dev,e,Lattice.det]
    ring
  rw [eq]
  exact mul_nonneg (sq_nonneg a) hpos

theorem diff (g : Dilate a x y) (i j : Point D) :
    (develop D (dev y) i).pt - (develop D (dev y) j).pt =
    a • ((develop D (dev x) i).pt - (develop D (dev x) j).pt) := by
  obtain ⟨b,e⟩ := g
  have act (z : Point D) : (develop D (dev y) z).pt = a • ((develop D (dev x) z).pt - b) := by
    simp only [develop,evaluate,dev,e]
    simp_rw [smul_comm _ a]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [smul_sub]
    rw [sum_sub_distrib, ← Finset.sum_smul, (simplex_point z).2.2, one_smul]
  rw [act,act,← smul_sub,sub_sub_sub_cancel_right]

theorem cost_le (g : Dilate a x y) (ha : 0 < a) (h : Polygon D)
    (s : Finset (Label D)) : cost D s y ≤ a * cost D s x := by
  obtain ⟨K,c,e,_⟩ := h.steiner_min (dev x) (s.image (asPoint D))
  unfold cost markedS
  rw [← e]
  refine (steiner_le (h.travel _) c).trans (scaled_weight K fun i j =>
    (h.joined _ i j).rescale _ ha ?_)
  intro u v
  rw [Plane.dist_def,g.diff,Lattice.N_smul,abs_of_pos ha]
  exact le_rfl

theorem charge_le (g : Dilate a x y) (ha : 0 < a) (h : Polygon D)
    (s : Finset (Label D)) (n : ℕ) : charge D s n y ≤ a * charge D s n x := by
  let r (w : V → Vec) := Rounded.ofPlane n ∘ develop D (dev w)
  refine ((joined h x).change (r x)).rescale (r y) ha ?_ s
  intro u v
  simp only [r,Function.comp_apply,Rounded.dist_def,g.diff,G_smul,abs_of_pos ha]
  exact le_rfl

theorem cost_eq (g : Dilate a x y) (ha : 0 < a) (h : Polygon D)
    (s : Finset (Label D)) : cost D s y = a * cost D s x := by
  refine le_antisymm (g.cost_le ha h s) ?_
  exact (le_inv_mul_iff₀ ha).mp ((g.rev ha).cost_le (inv_pos.mpr ha) h s)

theorem charge_eq (g : Dilate a x y) (ha : 0 < a) (h : Polygon D)
    (s : Finset (Label D)) (n : ℕ) : charge D s n y = a * charge D s n x := by
  refine le_antisymm (g.charge_le ha h s n) ?_
  exact (le_inv_mul_iff₀ ha).mp ((g.rev ha).charge_le (inv_pos.mpr ha) h s n)

end Dilate
end Oct.Extremal
