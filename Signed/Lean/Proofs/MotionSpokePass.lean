import MotionSpokeCut

/-! A spoke intercepts every octagonal route from a panel at a
predecessor to the target. We only need an attaining route. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked Oct.Lattice Oct.Smooth
namespace Oct.Motion.Spoke

variable {V : Type} [DecidableEq V] {T : Mesh V}
    {p : V → XY} {x y u : T.Pt}

theorem oct_mix {f : Face T.faces} (hx : x ∈ panel T.faces f)
    (hy : y ∈ panel T.faces f) (hu : u ∈ panel T.faces f)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    (eq : T.coords p u = mix t (T.coords p x) (T.coords p y)) :
    T.oct p x u + T.oct p u y = T.oct p x y := by
  have a : T.coords p x - T.coords p u = t • (T.coords p x - T.coords p y) := by
    rw [eq]
    unfold mix
    module
  have b : T.coords p u - T.coords p y = (1-t) • (T.coords p x - T.coords p y) := by
    rw [eq]
    unfold mix
    module
  rw [T.oct_panel p hx hu,T.oct_panel p hu hy,T.oct_panel p hx hy,a,b,
    N_smul,N_smul,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
  ring

variable [Fintype V]

theorem oct_route (w : V → ℝ) {l : List (Face T.faces)} {c : ℝ}
    (q : Route (panel T.faces) (develop T.faces (Mesh.placement p)) x y l c)
    (h : c = T.oct p x y) (hx : 0 < T.sweep w x) (hy : T.sweep w y < 0) :
    ∃ z, T.oct p x z + T.oct p z y = T.oct p x y ∧ T.sweep w z = 0 := by
  induction q with
  | nil => linarith
  | @step x u y l c f a b q ih =>
    have edge : T.oct p x u = dist (develop T.faces (Mesh.placement p) x)
        (develop T.faces (Mesh.placement p) u) := T.oct_panel p a b
    rw [← edge] at h
    have tail : T.oct p u y = c := le_antisymm q.bound (by linarith [T.oct_triangle p x u y])
    rcases lt_or_ge 0 (T.sweep w u) with pos | neg
    · obtain ⟨z,hz,e⟩ := ih tail.symm pos hy
      exact ⟨z,by linarith [T.oct_triangle p x z y,T.oct_triangle p x u z],e⟩
    · have d : 0 < T.sweep w x - T.sweep w u := by linarith
      let t := T.sweep w x / (T.sweep w x - T.sweep w u)
      have ht := (div_pos hx d).le
      have hu : t ≤ 1 := (div_le_one d).mpr (by linarith)
      obtain ⟨z,hz,e,a'⟩ := T.blend p ht hu a b
      have hmix := oct_mix a b hz ht hu a'
      refine ⟨z,by linarith [T.oct_triangle p x z y,T.oct_triangle p z u y],?_⟩
      rw [T.sweep_mix w e]
      field_simp
      ring

namespace Order
variable {z r i b : V} (o : Order T z)

theorem pass (edge : T.shares z r) (lo : 0 < o.cut r i) (hi : o.cut r b < 0)
    {f : Face T.faces} (fi : i ∈ f.val) (hx : x ∈ panel T.faces f) (p : V → XY) :
    ∃ u, T.supported u z r ∧
      T.oct p x u + T.oct p u (T.atLabel b) = T.oct p x (T.atLabel b) := by
  have left : 0 ≤ T.sweep (o.cut r) x := by
    refine Finset.sum_nonneg fun k _ => ?_
    rcases (Mesh.nn x k).eq_or_lt with e|e
    · rw [← e,mul_zero]
    refine mul_nonneg (le_of_not_gt fun v => ?_) e.le
    obtain ⟨iz,a⟩ := o.left.mp lo
    obtain ⟨kz,c⟩ := o.right.mp v
    exact o.barrier edge ⟨f,fi,T.pos_mem hx e⟩ iz kz a c
  rcases left.eq_or_lt with eq|pos
  · have diag : T.oct p x x = 0 := by rw [T.oct_panel p hx hx]; simp [N]
    exact ⟨x,o.cut_zero edge eq.symm,by rw [diag,zero_add]⟩
  obtain ⟨_,_,q⟩ := (T.polygon.joined (Mesh.placement p) x (T.atLabel b)).attained
    closed_panel (continuous_develop _ _)
  obtain ⟨u,a,b⟩ := oct_route (o.cut r) q rfl pos (by rwa [T.sweep_label])
  exact ⟨u,o.cut_zero edge b,a⟩

end Order
end Oct.Motion.Spoke
