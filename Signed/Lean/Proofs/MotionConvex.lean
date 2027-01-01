import MotionBary

/-! A minimizing set between an active pair is convex inside each
abstract panel. A balanced barycentric cut with distinguished zero
vertices is therefore entirely contained in the minimizing set. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.MST
namespace Oct.Motion

namespace Surface
variable {X V : Type} [TopologicalSpace X] {n : ℕ}
  (s : Surface X V n) {x y z a b : X}

theorem coordinate {z : X} (pos : 0 < s.d x y) (h : s.Straight x y) (hz : s.On x y z) :
    s.p z - s.p x = (s.d x z / s.d x y) • (s.p y - s.p x) := by
  by_cases hx : x = z
  · subst z; simp [s.diag]
  by_cases hy : z = y
  · subst z; rw [div_self pos.ne', one_smul]
  unfold On at hz
  have ht : s.d x z / s.d x y < 1 := (div_lt_one pos).mpr (by linarith [s.pos hy])
  apply s.subpoint h pos (div_pos (s.pos hx) pos) ht
  · rw [div_mul_cancel₀ _ pos.ne']
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ pos.ne']
    linarith

theorem aligned_path (pos : 0 < s.d x y) (h : s.Straight x y)
    (ha : s.On x y a) (hb : s.On x y b) (ab : s.Straight a b)
    (hz : s.On a b z) : s.On x y z := by
  have eq : s.d a b = |s.d x a - s.d x b| := by
    rw [← ab, ← sub_sub_sub_cancel_right (s.p a) (s.p b) (s.p x),
      s.coordinate pos h ha, s.coordinate pos h hb, ← sub_smul, ← sub_div,
      G_smul, abs_div, abs_of_pos pos, Oct.Rounded.G_sub_comm n (s.p y) (s.p x),
      h, div_mul_cancel₀ _ pos.ne']
  have k := s.reverse_on hz
  unfold On at *
  rcases le_total (s.d x a) (s.d x b) with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at eq
    linarith [s.tri x z y, s.tri x a z, s.tri z b y]
  · rw [abs_of_nonneg (sub_nonneg.mpr e),s.sym a b] at eq
    linarith [s.tri x z y, s.tri x b z, s.tri z a y]

end Surface

namespace Mesh
variable {V : Type} [DecidableEq V] [Fintype V] (T : Mesh V)

def PanelConvex (P : T.Pt → Prop) := ∀ (f : Face T.faces) (a b z : T.Pt),
  a ∈ panel T.faces f → b ∈ panel T.faces f → z ∈ panel T.faces f → P a → P b →
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → z.val = mix t a.val b.val → P z

omit [Fintype V] in
theorem between_convex (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p))
    {x y : V} (hxy : x ≠ y) (act : bottle (T.delta n p) x y = T.delta n p x y) :
    T.PanelConvex (T.between n p (T.atLabel x) (T.atLabel y)) := by
  let s := T.surface n p hp
  have h : s.Straight (s.label x) (s.label y) :=
    s.straight_of_clear (s.inj.ne hxy) (s.clear_if_active act)
  intro f a b z ha hb hz u v t ht hu e
  obtain ⟨z',_,e',c⟩ := T.blend p ht hu ha hb
  have eq : z' = z := Subtype.ext (e'.trans e.symm)
  exact s.aligned_path (s.pos (s.inj.ne hxy)) h u v
    (T.on_panel n p ha hb).symm (T.on_mix n p ha hb hz ht hu (eq ▸ c))

variable {T} {f : Face T.faces} {i j x y : V} {P : T.Pt → Prop} {w : V → ℝ}
  {z : T.Pt}

theorem edge_convex (hp : T.PanelConvex P) (hx : P (T.atLabel x)) (hy : P (T.atLabel y))
    (hxy : x ≠ y) (hz : T.supported z x y) : P z := by
  by_cases a : z = T.atLabel x
  · exact a.symm ▸ hx
  by_cases b : z = T.atLabel y
  · exact b.symm ▸ hy
  obtain ⟨i,j⟩ := nonzero_ends hz a b
  obtain ⟨f,fz⟩ := panel_cover z
  have sum := supported_sum hz hxy
  refine hp f _ _ z (dirac_mem (T.pos_mem fz i)) (dirac_mem (T.pos_mem fz j))
    fz hx hy _ j.le (by linarith) ?_
  funext k
  change z.val k = (1-z.val y) * dirac x k + z.val y * dirac y k
  by_cases e : k = x
  · subst k; simp [dirac,hxy]; linarith
  by_cases h : k = y
  · subst k; simp [dirac,hxy.symm]
  simp [dirac,e,h,hz k e h]

/-- For every pair of opposite signs the cut supplies an interior point.
A zero coefficient at the second endpoint is handled by that vertex. -/
def EdgeZeros (T : Mesh V) (P : T.Pt → Prop) (w : V → ℝ) : Prop :=
  ∀ i j, T.shares i j → w i ≠ 0 → w i * w j ≤ 0 →
    ∃ a, T.supported a i j ∧ 0 < a.val j ∧ T.sweep w a = 0 ∧ P a

theorem pivot {k : V} (hp : T.PanelConvex P) (edges : T.EdgeZeros P w)
    (hz : z ∈ panel T.faces f) (eq : f.val = {i,j,k}) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (hi : w i ≠ 0) (le : w i * w j ≤ 0) (le' : w i * w k ≤ 0)
    (zero : T.sweep w z = 0) : P z := by
  have a : i ∈ f.val := by simp [eq]
  have b : j ∈ f.val := by simp [eq]
  have c : k ∈ f.val := by simp [eq]
  obtain ⟨u,hu,pu,zu,hpu⟩ := edges i j ⟨f,a,b⟩ hi le
  obtain ⟨v,hv,pv,zv,hpv⟩ := edges i k ⟨f,a,c⟩ hi le'
  obtain ⟨t,ht,h1,e⟩ := join_zeros hz eq ij ik jk hi hu hv pu pv zu zv zero
  exact hp f u v z (supported_panel hu a b) (supported_panel hv a c) hz hpu hpv t ht h1 e

theorem all_zeros (hp : T.PanelConvex P) (hx : P (T.atLabel x)) (hy : P (T.atLabel y))
    (hxy : x ≠ y) (hw : ∀ i, i ≠ x → i ≠ y → w i ≠ 0)
    (edges : T.EdgeZeros P w) (zero : T.sweep w z = 0) : P z := by
  obtain ⟨f,hf⟩ := panel_cover z
  rcases balance_zero zero with h | ⟨i,j,hi,hj,pi,pj⟩
  · apply edge_convex hp hx hy hxy
    intro k a b
    exact le_antisymm (le_of_not_gt (fun t => hw k a b (h _ t))) (nn _ _)
  · have ij : i ≠ j := by rintro rfl; linarith
    obtain ⟨k,ik,jk,eq⟩ := third_vertex (T.pos_mem hf hi) (T.pos_mem hf hj) ij
    rcases le_total (w k) 0 with h|h
    · exact pivot hp edges hf eq ij ik jk pi.ne'
        (mul_nonpos_of_nonneg_of_nonpos pi.le pj.le)
        (mul_nonpos_of_nonneg_of_nonpos pi.le h) zero
    · have eq' : f.val = {j,i,k} := by rw [eq, Finset.insert_comm]
      exact pivot hp edges hf eq' ij.symm jk ik pj.ne
        (mul_nonpos_of_nonpos_of_nonneg pj.le pi.le)
        (mul_nonpos_of_nonpos_of_nonneg pj.le h) zero

end Mesh
end Oct.Motion
