import OctGaugeUnit
import BridgePolygon
import OctDilation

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

theorem scale_bottle [Finite V] {q : V → XY} {c : ℝ} (hc : 0 < c) (g : Dilate c p q)
    (T : Mesh V) (i j : V) :
    bottle (base T q) i j ≤ c * bottle (base T p) i j := by
  apply bottle_le (mul_nonneg hc.le (bottle_nonneg _ _ _))
  refine (reach_at (base T p) i j).map id ?_
  intro x y h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc.le)
  apply (T.polygon.joined (dev p) (T.atLabel x) (T.atLabel y)).rescale
    (develop T.faces (dev q)) hc
  intro u v
  rw [Plane.dist_def,g.diff,Lattice.N_smul,abs_of_pos hc]
  exact le_rfl

theorem level_mass {B : V → V → ℝ} (h : Ultra B) {S : Finset V} (ne : S.Nonempty)
    {δ : ℝ} (d : 0 ≤ δ) (high : ((S.card:ℝ)-1) * δ ≤ mass B S)
    (up : ∀ i ∈ S, ∀ j ∈ S, B i j ≤ δ) {i j : V} (hi : i ∈ S) (hj : j ∈ S)
    (diff : i ≠ j) : B i j = δ := by
  let C := fun x y : V => if x=y then (0:ℝ) else δ
  have iso : Ultra C := by
    refine ⟨fun _ => ite_eq_left rfl,fun x y => by simp [C,eq_comm],?_,?_⟩
    · intro x y z
      by_cases eq : x=y
      · subst x
        exact le_max_right _ _
      rw [show C x y = δ from ite_eq_right eq]
      exact le_max_of_le_left (by unfold C; split; exact d; exact le_rfl)
    · intro x y
      unfold C
      split <;> simp [d]
  have money := mass_of_level (δ:=δ) iso ne (fun _ _ _ _ e => ite_eq_right e)
  apply (up i hi j hj).antisymm
  by_contra! lt
  have all : ∀ x ∈ S, ∀ y ∈ S, B x y ≤ C x y := by
    intro x hx y hy
    by_cases e : x=y
    · subst y
      rw [h.self,iso.self]
    · exact (up x hx y hy).trans_eq (ite_eq_right e).symm
  have smaller := mass_strict h iso all hi hj (lt.trans_eq (ite_eq_right diff).symm)
  exact (smaller.trans_eq money).not_ge high

variable [Fintype M] [DecidableEq M] [Fintype J] [Fintype V]

omit [DecidableEq M] in
theorem factor_pos (many : 2 ≤ Fintype.card M) : 0 < factor M :=
  mul_pos alpha_pos (by exact_mod_cast (by omega : 0 < Fintype.card M))

omit [DecidableEq M] in
theorem Perfect.level (h : Perfect A T a p) (many : 2 ≤ Fintype.card M)
    (i j : V) : bottle (base T p) i j ≤ (factor M)⁻¹ := by
  have g := factor_pos many
  by_cases same : i=j
  · subst j
    rw [bottle_self]
    exact (inv_pos.mpr g).le
  have ne : T.idx i ≠ T.idx j := fun e => same (congrArg Subtype.val e)
  have e := Bridge.RealGeometry.polygon_level T.polygon h.2.1 ne
  rw [bott_idx] at e
  have f : Dilate (factor M) p (factor M • p) := ⟨0,fun _ => by rw [sub_zero];rfl⟩
  simpa only [e,mul_one] using scale_bottle (inv_pos.mpr g) (f.rev g) T i j

end Oct.FixedType
