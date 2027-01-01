import OctLatticeParameter
import BridgeFixed
import MotionBalance

/-!
The original leaf names determine the common parameter and all lengths against any positive model.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset Motion.PlaneLift
open scoped Classical

namespace Assembly

open Motion (Tree Mesh XY normal)
open Bridge.Rooted
variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
    {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
    {A : Tree M J} {p : V → XY} {q : W → XY}
    {s t : ℝ} {l k : M ⊕ J → ℝ}
    {Y : Node M J → T.Pt} {Z : Node M J → U.Pt}

theorem scaled_node (A : Tree M J) (s t : ℝ) (l : M ⊕ J → ℝ) (i : Node M J) :
    A.nodePoint s (t • l) i = t • A.nodePoint s l i := by
  cases i <;> simp [Tree.nodePoint]

theorem fixed_mark (f : Fixed A T a p s l Y) (i : Option M) :
    p (a i) = A.nodePoint s l (leaf i) := by
  have val := f.coords (leaf i)
  rwa [f.placed,T.at_coords] at val

private def horiz (i : Option M) : (Option M → XY) →ₗ[ℝ] ℝ where
  toFun p := (p i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def vert (i : Option M) : (Option M → XY) →ₗ[ℝ] ℝ where
  toFun p := (p i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fixed_linear {x y : Option M → XY}
    (h : ∀ L : (Option M → XY) →ₗ[ℝ] ℝ, L x ≤ L y) : x = y := by
  have eq (L : (Option M → XY) →ₗ[ℝ] ℝ) : L x = L y :=
    le_antisymm (h L) (neg_le_neg_iff.mp (h (-L)))
  exact funext fun i => Prod.ext (eq (horiz i)) (eq (vert i))

variable [Fintype M] [Fintype J]

/-- A normal functional at the first parameter annihilates its own leaf
positions. The other tree pays strictly positive colour-two length. -/
theorem fixed_parameters (many : 2 ≤ Fintype.card M)
    (f : Frozen A T a p s l Y) (g : Fixed A U b q t k Z) (pos : ∀ e, 0 < k e)
    (h : p ∘ a = q ∘ b) : s = t ∧ l = k := by
  have size := A.edge_count
  rw [Fintype.card_sum] at size
  let _ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have same : A.leaf s l = A.leaf t k := by
    funext i
    have e : p (a (some i)) = q (b (some i)) := congrFun h (some i)
    rwa [fixed_mark f.toFixed,fixed_mark g] at e
  have val := A.read_normal s t k
  rw [← same,A.read_normal,sub_self,mul_zero,zero_mul] at val
  have eq : t = s := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp val.symm).resolve_right
    (A.third_pos k pos).ne')).resolve_left (neg_ne_zero.mpr u_pos.ne'))
  rw [eq] at same
  exact ⟨eq.symm,A.leaf_injective f.lo f.hi same⟩

end Assembly

end
end Oct.Lattice
