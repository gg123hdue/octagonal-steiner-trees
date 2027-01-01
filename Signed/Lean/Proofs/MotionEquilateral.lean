import MotionCells

/-! The saturated chord system produces an actual ear-grown polygon
with the same vertex type. Its triangular faces have noncollinear
developed vertices. A metric comparison between the two polygons is a
different assertion. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Smooth Oct.Lattice Oct.MST
open scoped Topology
namespace Oct.Motion

theorem dependent_of_det {x y : XY} (hx : x ≠ 0) (e : det x y = 0) :
    ∃ t : ℝ, y = t • x := by
  unfold det at e
  by_cases a : x.1 = 0
  · have b : x.2 ≠ 0 := fun h => hx (Prod.ext a h)
    have c : y.1 = 0 := (mul_eq_zero.mp (by linarith [show x.1 * y.2 = 0 by rw [a,zero_mul]] :
      x.2 * y.1 = 0)).resolve_left b
    exact ⟨y.2/x.2,Prod.ext (by simp [a,c]) (div_mul_cancel₀ _ b).symm⟩
  · refine ⟨y.1/x.1, Prod.ext (div_mul_cancel₀ _ a).symm ?_⟩
    change y.2 = y.1 / x.1 * x.2
    field_simp
    linarith

theorem unit_det (n : ℕ) {x y : XY} {l : ℝ} (hl : 0 < l)
    (a : G n x = l) (b : G n y = l) (d : G n (x-y) = l) : det x y ≠ 0 := by
  intro h
  have hx : x ≠ 0 := by intro e; rw [e,G_zero] at a; exact hl.ne a
  obtain ⟨t,ht⟩ := dependent_of_det hx h
  rw [ht,G_smul,a] at b
  have ab : |t| = 1 := mul_right_cancel₀ hl.ne' (b.trans (one_mul _).symm)
  have diff : x-y = (1-t) • x := by rw [sub_smul, one_smul, ht]
  rw [diff,G_smul,a] at d
  rcases le_total 0 t with u|u
  · rw [abs_of_nonneg u] at ab
    rw [ab,sub_self,abs_zero,zero_mul] at d
    exact hl.ne d
  · rw [abs_of_nonpos u] at ab
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-t)] at d
    nlinarith

namespace Mesh
variable {V : Type} [DecidableEq V]

def Equilateral (T : Mesh V) (n : ℕ) (p : V → XY) (l : ℝ) : Prop :=
  ∀ x y, x ≠ y → T.shares x y → G n (p x - p y) = l

theorem noncollinear {T : Mesh V} {n : ℕ} {p : V → XY} {l : ℝ}
    (hp : T.Equilateral n p l) (hl : 0 < l) {f : Face T.faces} {i j k : V}
    (a : i ∈ f.val) (b : j ∈ f.val) (c : k ∈ f.val)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    det (p j - p i) (p k - p i) ≠ 0 := by
  apply unit_det n hl (hp _ _ ij.symm ⟨f,b,a⟩) (hp _ _ ik.symm ⟨f,c,a⟩)
  rw [sub_sub_sub_cancel_right]
  exact hp _ _ jk ⟨f,b,c⟩

end Mesh

namespace Layout
variable {M J K : Type} [Fintype M] [Fintype K]
  [DecidableEq M] [DecidableEq K] {z : Layout M J K}
  {T : Mesh (Labels M K)} {n : ℕ}
  {hp : Positive T.faces (Mesh.placement z.p)} {c : T.Cycle}

/-- Each new edge has the common smooth length, measured intrinsically
on the original mesh and directly in the development. -/
theorem Rigid.cells (h : z.Rigid (c.survey (.inl none) n z.p hp)) :
    ∃ (U : Mesh (Labels M K)) (l : ℝ), 0 < l ∧ U.Equilateral n z.p l ∧
      (∀ i j, i ≠ j → bottle (T.delta n z.p) i j = l) ∧
      ∀ i j, i ≠ j → U.shares i j → T.delta n z.p i j = l := by
  let g := c.survey (.inl none) n z.p hp
  have hn : 3 ≤ Fintype.card (Labels M K) := by
    have first := T.polygon
    obtain ⟨a⟩ := Number.order_exists first
    have count := a.many
    rw [Finset.eq_univ_of_forall T.full,Finset.card_univ] at count
    omega
  have distinct : Cells.Distinct g.order (Fintype.card (Labels M K)) :=
    fun i j ij hj he => ij.ne (g.inject _ (ij.trans hj) _ hj he)
  obtain ⟨D,ok,full⟩ := Cells.triangulate distinct hn g.covers h.triangulation
  let U : Mesh (Labels M K) := ⟨D,ok.polygon,full⟩
  obtain ⟨l,hl,levels,lengths⟩ := h.common
  have all_lengths (i j : Labels M K) (ne : i ≠ j) (e : U.shares i j) :
      g.d z.p i j = l ∧ g.G (z.p i - z.p j) = l := by
    obtain ⟨f,fi,fj⟩ := e
    obtain ⟨a,ha,hpair⟩ := ok.links i j ne ⟨f.val,f.property,fi,fj⟩
    have he : g.d z.p (g.order a.1) (g.order a.2) = l ∧
        g.G (z.p (g.order a.1) - z.p (g.order a.2)) = l := lengths ⟨a,ha⟩
    rcases hpair with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact he
    · rw [g.symmetric.self_of_nhds (g.order a.2) (g.order a.1)]
      exact ⟨he.1,(Oct.Rounded.G_sub_comm n _ _).trans he.2⟩
  exact ⟨U,l,hl,fun i j k e => (all_lengths i j k e).2,levels,
    fun i j k e => (all_lengths i j k e).1⟩

end Layout
end Oct.Motion
