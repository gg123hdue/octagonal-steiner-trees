import MotionDirections
import MotionCore

/-! A signed trivalent tree rooted at one mark. The remaining marks have
type M and the junctions have type J. Every nonroot vertex names its
incoming edge. An equivalence lists the outgoing edges without omissions
or duplicates, and strictly increasing depths exclude directed cycles. -/

set_option autoImplicit false
noncomputable section
namespace Oct.Motion
open Oct.Lattice

structure Tree (M J : Type) where
  outgoing : Option (J × Bool) ≃ M ⊕ J
  depth : M ⊕ J → ℕ
  step : ∀ j b, depth (.inr j) < depth (outgoing (some (j,b)))
  sgn : M ⊕ J → ℝ
  unit : ∀ e, sgn e * sgn e = 1
  flip : ∀ j b, sgn (outgoing (some (j,b))) = -sgn (.inr j)
  colour : M ⊕ J → Colour
  before : ∀ j b, colour (.inr j) ≠ colour (outgoing (some (j,b)))
  after : ∀ j, colour (outgoing (some (j,true))) ≠ colour (outgoing (some (j,false)))

namespace Tree
variable {M J : Type} (T : Tree M J)

abbrev child (j : J) (b : Bool) := T.outgoing (some (j,b))

theorem sgn_ne_zero (e : M ⊕ J) : T.sgn e ≠ 0 := by
  intro h
  have := T.unit e
  simp [h] at this

theorem parent_lt {e : M ⊕ J} {j : J} {b : Bool}
    (h : T.outgoing.symm e = some (j,b)) : T.depth (.inr j) < T.depth e := by
  rw [← T.outgoing.apply_symm_apply e, h]
  exact T.step _ _

/-- Linear path integration, with all signs already included in the displacements. -/
def integrate (e : M ⊕ J) :
    ((M ⊕ J) → ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  match h : T.outgoing.symm e with
  | none => LinearMap.proj e
  | some (j, _) => integrate (.inr j) + LinearMap.proj e
termination_by T.depth e
decreasing_by exact T.parent_lt h

def diff (t : ℝ) : ((M ⊕ J) → ℝ) →ₗ[ℝ] ((M ⊕ J) → ℝ × ℝ) where
  toFun l e := (T.sgn e * l e) • ray t (T.colour e)
  map_add' l k := by funext e; simp [mul_add, add_smul]
  map_smul' c l := by funext e; simp [mul_smul, mul_left_comm]

def position (t : ℝ) (e : M ⊕ J) : ((M ⊕ J) → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (T.integrate e).comp (T.diff t)

def leaf (t : ℝ) : ((M ⊕ J) → ℝ) →ₗ[ℝ] (M → ℝ × ℝ) :=
  LinearMap.pi (fun m => T.position t (.inl m))

theorem leaf_apply (t : ℝ) (l : (M ⊕ J) → ℝ) (m : M) :
    T.leaf t l m = T.position t (.inl m) l := rfl

theorem first (t : ℝ) (l : (M ⊕ J) → ℝ) :
    T.position t (T.outgoing none) l = T.diff t l (T.outgoing none) := by
  rw [position, LinearMap.comp_apply, integrate, Equiv.symm_apply_apply]
  rfl

theorem next (t : ℝ) (l : (M ⊕ J) → ℝ) (j : J) (b : Bool) :
    T.position t (T.child j b) l =
      T.position t (.inr j) l + T.diff t l (T.child j b) := by
  unfold child position
  rw [LinearMap.comp_apply, integrate, Equiv.symm_apply_apply]
  rfl

theorem leaf_affine (s t : ℝ) (l : (M ⊕ J) → ℝ) :
    T.leaf t l = T.leaf s l + (t-s) • (T.leaf 1 l - T.leaf 0 l) := by
  have hd : T.diff t l = T.diff s l + (t-s) • (T.diff 1 l - T.diff 0 l) := by
    funext e
    simp only [diff, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    rw [ray_affine s t, smul_add, smul_comm (T.sgn e * l e) (t-s), smul_sub]
  funext m
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, leaf_apply, position,
    LinearMap.comp_apply, hd, map_add, map_smul, map_sub]

variable [Fintype M] [Fintype J]

include T in
theorem edge_count : Fintype.card (M ⊕ J) + 1 = 2 * Fintype.card M := by
  have h := Fintype.card_congr T.outgoing
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum] at h ⊢
  omega

theorem all_fixed {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (l : M ⊕ J → ℝ)
    (h : T.leaf t l = 0) (e : M ⊕ J) : T.position t e l = 0 := by
  let d := Finset.univ.sup T.depth
  have hd (i : M ⊕ J) : T.depth i ≤ d := Finset.le_sup (f := T.depth) (Finset.mem_univ i)
  suffices ∀ n (i : M ⊕ J), d - T.depth i < n → T.position t i l = 0 from
    this (d+1) e (by omega)
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rintro (m|j) hlt
    · exact congrFun h m
    have eq (b : Bool) :
        (T.sgn (T.child j b) * l (T.child j b)) • ray t (T.colour (T.child j b)) =
          - T.position t (.inr j) l := by
      have hs : T.depth (.inr j) < T.depth (T.child j b) := T.step j b
      have hi := ih (T.child j b) (by have := hd (T.child j b); omega)
      rw [T.next] at hi
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hi)
    have hh := stationary_fork (ray_transverse h0 h1 _ _ (T.after j)) (eq true) (eq false)
    exact neg_eq_zero.mp hh

theorem leaf_injective {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Function.Injective (T.leaf t) := by
  intro x y he
  have hp := T.all_fixed h0 h1 (x-y) (by rw [map_sub, he, sub_self])
  apply sub_eq_zero.mp
  funext e
  have hd : T.diff t (x-y) e = 0 := by
    obtain ⟨b,rfl⟩ := T.outgoing.surjective e
    rcases b with _|⟨j,b⟩
    · rw [← T.first, hp]
    · have := T.next t (x-y) j b
      rw [hp, hp, zero_add] at this
      exact this.symm
  change (T.sgn e * (x-y) e) • ray t (T.colour e) = 0 at hd
  exact (mul_eq_zero.mp ((smul_eq_zero.mp hd).resolve_right
    (ray_ne_zero _ _))).resolve_left (T.sgn_ne_zero e)

end Tree
end Oct.Motion
