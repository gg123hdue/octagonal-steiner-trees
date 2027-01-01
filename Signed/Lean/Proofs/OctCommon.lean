import OctGaugeLevel

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [DecidableEq M] [Fintype J] [Fintype V]

theorem equal_levels (tidy : Tidy A)
    (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y)
    (h : 1 ≤ Oct.alpha * plain T.faces (anchors T a) p)
    (i j : Option M) (ne : i ≠ j) :
    bottle (base T p) (a i) (a j) = (factor M)⁻¹ := by
  have top (u v : Option M) : bottle (base T p) (a u) (a v) ≤ (factor M)⁻¹ := by
    obtain ⟨U,q,g,ge⟩ := improve tidy (Gauge.threshold_support u v) many small f h
    exact ge.trans (g.level many _ _)
  have upper : ∀ x ∈ endsAt a, ∀ y ∈ endsAt a, bottle (base T p) x y ≤ (factor M)⁻¹ := by
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact top u v
  have mark (u) : a u ∈ endsAt a := mem_image.mpr ⟨u,mem_univ _,rfl⟩
  have positive := factor_pos many
  refine level_mass (bottle_ultra (base_symm T p)) ⟨_,mark i⟩
    (inv_pos.mpr positive).le ?_ upper (mark i) (mark j) (a.injective.ne ne)
  apply le_of_mul_le_mul_left _ alpha_pos
  unfold anchors at h
  rw [plain_eq] at h
  rw [endsAt,card_image_of_injective _ a.injective,card_univ,Fintype.card_option,
      Nat.cast_add,Nat.cast_one,add_sub_cancel_right,←mul_assoc,mul_inv_cancel₀ positive.ne']
  exact h

end Oct.FixedType
