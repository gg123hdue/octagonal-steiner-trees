import MotionDrawing

/-! Simultaneously scaling the labels and every tree length. In particular,
the same abstract lifts of all points and closed arms serve after normalization. -/

set_option autoImplicit false
noncomputable section
open Oct.Marked
namespace Oct.Motion
namespace Mesh
variable {V : Type} [DecidableEq V] (U : Mesh V)

theorem coords_scale (p : V → XY) (c : ℝ) (x : U.Pt) :
    U.coords (c • p) x = c • U.coords p x := by
  change (∑ i ∈ vertices U.faces, x.val i • c • p i) =
    c • ∑ i ∈ vertices U.faces, x.val i • p i
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)

theorem positive_scale {p : V → XY} (hp : Positive U.faces (placement p))
    {c : ℝ} (hc : c ≠ 0) : Positive U.faces (placement (c • p)) := by
  intro f g adj x hx y hy e
  apply hp f g adj x hx y hy
  apply Plane.ext
  have eq : U.coords (c • p) x = U.coords (c • p) y := congrArg Plane.pt e
  rw [U.coords_scale,U.coords_scale] at eq
  exact smul_right_injective _ hc eq

end Mesh
namespace Tree
variable {M J V : Type} [DecidableEq V] {T : Tree M J} {U : Mesh V}
    {home : Option M ↪ Label U.faces} {p : V → XY} {t : ℝ} {len : M ⊕ J → ℝ}

theorem node_scale (T : Tree M J) (t : ℝ) (len : M ⊕ J → ℝ) (c : ℝ) (x : Node M J) :
    T.nodePoint t (c • len) x = c • T.nodePoint t len x := by
  cases x with
  | none => exact (smul_zero _).symm
  | some e => exact map_smul (T.position t e) c len

def Drawing.homothety {O : XY} (h : T.Drawing U home p O t len) (c : ℝ) :
    T.Drawing U home (c • p) (c • O) t (c • len) where
  lift := h.lift
  mark := h.mark
  developed x := by rw [U.coords_scale,h.developed,smul_add,T.node_scale]
  straight e := by
    obtain ⟨u,start,finish,cont,line⟩ := h.straight e
    refine ⟨u,start,finish,cont,?_⟩
    intro s hs
    rw [U.coords_scale,U.coords_scale,U.coords_scale,line _ hs]
    unfold mix
    rw [smul_add,smul_comm c,smul_comm c s]

def Drawing.scale (h : T.Drawing U home p 0 t len) (c : ℝ) :
    T.Drawing U home (c • p) 0 t (c • len) :=
  (smul_zero c : c • (0 : XY) = 0) ▸ h.homothety c

theorem scale_budget [Fintype M] [Fintype J] (a : ℝ) (ha : 0 ≤ a)
    (nn : ∀ e, 0 ≤ len e) (one : ∑ e, len e = 1) :
    (∀ e, 0 ≤ (a • len) e) ∧ ∑ e, (a • len) e = a := by
  refine ⟨fun e => mul_nonneg ha (nn e),?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,one,mul_one]

end Tree
end Oct.Motion
