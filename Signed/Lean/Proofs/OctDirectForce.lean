import OctNonsmooth
import Mathlib.Analysis.Convex.Cone.Extension

/-! Extract edge supports from a minimum of a sum of octagonal norms.
The variation is an arbitrary subspace, so the argument also covers
specified resolutions with zero links and constrained endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Direct
open Oct.Lattice
open scoped Classical
local notation "V" => (ℝ × ℝ)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A common norming functional vanishing on every allowed motion.
An extra coordinate avoids any need for a complement of the motion space. -/
theorem norming (p : E → ℝ) (pn : ∀ x, 0 ≤ p x)
    (hom : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x)
    (add : ∀ x y, p (x + y) ≤ p x + p y)
    (W : Submodule ℝ E) (a : E) (minim : ∀ y ∈ W, p a ≤ p (a+y)) :
    ∃ L : E →ₗ[ℝ] ℝ, L a = p a ∧ (∀ y ∈ W, L y = 0) ∧ ∀ v, L v ≤ p v := by
  let s : Submodule ℝ (ℝ × E) :=
    { carrier := {z | z.2 - z.1 • a ∈ W}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change x.2 + y.2 - (x.1 + y.1) • a ∈ W
        rw [add_smul,add_sub_add_comm]
        exact W.add_mem hx hy
      smul_mem' := by
        intro c x hx
        change c • x.2 - (c * x.1) • a ∈ W
        rw [mul_smul,← smul_sub]
        exact W.smul_mem c hx }
  let f : (ℝ × E) →ₗ.[ℝ] ℝ := (p a • LinearMap.fst ℝ ℝ E).toPMap s
  let N : (ℝ × E) → ℝ := fun z => p z.2
  have h (z : f.domain) : f z ≤ N z := by
    change p a * z.val.1 ≤ p z.val.2
    rcases le_or_gt z.val.1 0 with c|c
    · exact (mul_nonpos_of_nonneg_of_nonpos (pn _) c).trans (pn _)
    have mem : z.val.2 - z.val.1 • a ∈ W := z.property
    have k := minim _ (W.smul_mem z.val.1⁻¹ mem)
    rw [smul_sub, inv_smul_smul₀ c.ne', add_sub_cancel] at k
    rw [hom _ (inv_pos.mpr c)] at k
    rw [mul_comm]
    exact (le_inv_mul_iff₀ c).mp k
  obtain ⟨g,ext,le⟩ := exists_extension_of_le_sublinear f N
    (fun c hc z => hom c hc z.2) (fun x y => add x.2 y.2) h
  let L := g.comp (LinearMap.inr ℝ ℝ E)
  have eq (t : ℝ) (x : E) (m : x - t • a ∈ W) : g (t,x) = p a * t := ext ⟨(t,x),m⟩
  have p0 : p 0 = 0 := by
    have z := hom 2 (by norm_num) 0
    rw [smul_zero] at z
    linarith
  have nil : g ((1:ℝ),(0:E)) = 0 := by
    have u := le (1,0)
    have w := le (-(1,0))
    rw [map_neg] at w
    change _ ≤ p 0 at u
    change _ ≤ p (-(0:E)) at w
    rw [neg_zero] at w
    linarith
  refine ⟨L,?_,?_,fun v => le (0,v)⟩
  · change g (0,a) = _
    have k := eq 1 a (by simp)
    rw [show ((1:ℝ),a) = (1,0)+(0,a) by simp,map_add,nil,zero_add,mul_one] at k
    exact k
  · intro y hy
    change g (0,y) = _
    rw [eq 0 y (by simpa using hy),mul_zero]

variable {ι : Type*} [Fintype ι]

def mass (z : ι → V) := ∑ i, N (z i)

theorem mass_nonneg (z : ι → V) : 0 ≤ mass z :=
  Finset.sum_nonneg (fun _ _ => N_nonneg _)

theorem mass_smul (c : ℝ) (hc : 0 < c) (z : ι → V) : mass (c • z) = c * mass z := by
  simp only [mass,Pi.smul_apply,N_smul,abs_of_pos hc,Finset.mul_sum]

theorem mass_add (x y : ι → V) : mass (x+y) ≤ mass x + mass y := by
  simp only [mass,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => N_add_le _ _)

end Oct.Direct
