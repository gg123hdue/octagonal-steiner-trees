import MotionConclusion
import Mathlib.Algebra.Order.Group.MinMax

/-!
Every finite instance retracts nonexpansively to a compact coordinate square.
-/

set_option autoImplicit false

namespace Oct.Lattice

noncomputable section

open Marked Finset
open Motion.PlaneLift
open scoped Classical

namespace Box

abbrev Square (R : ℝ) := ↥(Set.Icc (-R) R) × ↥(Set.Icc (-R) R)

variable {R : ℝ}

def pt (z : Square R) : Plane := ⟨(z.1.val,z.2.val)⟩

theorem injective : Function.Injective (pt (R:=R)) := by
  intro x y eq
  obtain ⟨a,b⟩ := Prod.mk.inj (congrArg Plane.pt eq)
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

theorem continuous : Continuous (pt (R:=R)) := by
  apply continuous_plane_mk.comp (f:=fun z : Square R => (z.1.val,z.2.val))
  exact (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd)

def metric (x y : Square R) := dist (pt x) (pt y)

theorem trip : Travel (metric (R:=R)) :=
  ⟨fun _ => dist_self _,fun _ _ => dist_comm _ _,
    fun _ _ => dist_nonneg,fun _ _ _ => dist_triangle _ _ _⟩

theorem cont : Continuous (fun z : Square R × Square R => metric z.1 z.2) :=
  (continuous.comp continuous_fst).dist (continuous.comp continuous_snd)

def clamp (h : 0 ≤ R) (s : ℝ) : ↥(Set.Icc (-R) R) :=
  ⟨max (min s R) (-R),le_max_right _ _,max_le (min_le_right _ _) (by linarith)⟩

theorem fixed (h : 0 ≤ R) {s : ℝ} (hs : |s| ≤ R) : (clamp h s).val = s := by
  obtain ⟨a,b⟩ := abs_le.mp hs
  exact (congrArg (fun x => max x (-R)) (min_eq_left b)).trans (max_eq_left a)

theorem clips (h : 0 ≤ R) (s t : ℝ) :
    |(clamp h s).val - (clamp h t).val| ≤ |s-t| :=
  (abs_max_sub_max_le_abs _ _ _).trans (by
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (s-t))] using
      abs_min_sub_min_le_max s R t R)

def project (h : 0 ≤ R) (x : Plane) : Square R := (clamp h x.pt.1,clamp h x.pt.2)

theorem nonexpansive (h : 0 ≤ R) (x y : Plane) :
    metric (project h x) (project h y) ≤ dist x y := by
  have a := clips h x.pt.1 y.pt.1
  have b := clips h x.pt.2 y.pt.2
  exact add_le_add (max_le_max a b) (mul_le_mul_of_nonneg_left (min_le_min a b) q_nn)

theorem contains (s : Finset Plane) :
    ∃ (R : ℝ) (h : 0 ≤ R), ∀ x ∈ s, pt (project h x) = x := by
  let R := ∑ x ∈ s, N x.pt
  have h : 0 ≤ R := sum_nonneg (fun _ _ => N_nonneg _)
  refine ⟨R,h,?_⟩
  intro x hx
  have b : N x.pt ≤ R := single_le_sum (fun _ _ => N_nonneg _) hx
  exact Plane.ext (Prod.ext (fixed h ((fst_le_N x.pt).trans b))
    (fixed h ((snd_le_N x.pt).trans b)))

theorem lower (s : Finset Plane) (h : 0 ≤ R) :
    steiner metric (s.image (project h)) ≤ steiner dist s := by
  obtain ⟨L,net⟩ := exists_network s
  apply le_csInf (show (netCosts dist s).Nonempty from ⟨_,L,net,rfl⟩)
  rintro _ ⟨K,k,rfl⟩
  have small : Network (s.image (project h)) (push (project h) K) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (k a ha b hb).push _
  exact (steiner_le trip small).trans (weight_mono _ K (fun e _ => nonexpansive h e.1 e.2))

end Box

end
end Oct.Lattice
