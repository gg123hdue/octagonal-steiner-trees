import OctForces
import OctLatticeFace
import Mathlib.Tactic.LinearCombination

/-! Elementary rigidity of a balanced triple in dimension two.
All comparisons are support evaluations. The argument works for any
two dual unit balls with the stated cross inequalities. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Pressure
variable {x y z u v w p q a c d : Vec}

theorem coordinates (hne : Lattice.det x y ≠ 0) (z : Vec) :
    ∃ a b : ℝ, z = a • x + b • y := by
  refine ⟨Lattice.det z y / Lattice.det x y,Lattice.det x z / Lattice.det x y,?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> unfold Lattice.det <;> ring

theorem independent (hxu : dot x u = 1) (hyv : dot y v = 1)
    (hyu : -1 < dot y u ∧ dot y u < 0) (hxv : dot x v < 0)
    (hl : -1 ≤ dot x v) : Lattice.det x y ≠ 0 := by
  intro hd
  have he : dot x u * dot y v - dot y u * dot x v =
      Lattice.det x y * Lattice.det u v := by
    unfold dot Lattice.det
    ring
  rw [hd,hxu,hyv,zero_mul] at he
  nlinarith [mul_neg_of_pos_of_neg (show 0 < dot y u + 1 by linarith [hyu.1]) hxv]

/-- The two support tests force a=0,b=1 for 0 ≤ b ≤ 1. -/
theorem coeff {a b u v s t : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hu : -1 < u ∧ u < 0) (hv : v < 0) (hs : s ≤ 1) (ht : t ≤ 1)
    (h₁ : a*u + b*s = 1) (h₂ : (b-a-1)*v + b*t = 1) : a = 0 ∧ b = 1 := by
  have sl : b*s ≤ b := by nlinarith
  have tl : b*t ≤ b := by nlinarith
  have ha : a ≤ 0 := by
    by_contra! hp
    linarith [mul_neg_of_pos_of_neg hp hu.2]
  have ha' : b-a-1 ≤ 0 := by
    by_contra! hp
    linarith [mul_neg_of_pos_of_neg hp hv]
  have e : a = 0 := by
    by_contra he
    have lt := lt_of_le_of_ne ha he
    linarith [mul_neg_of_neg_of_pos lt (show 0 < u+1 by linarith [hu.1])]
  rw [e,zero_mul] at h₁
  exact ⟨e,by linarith⟩

structure Fork (x y z v w : Vec) : Prop where
  balanced : x+y+z=0
  left : dot y v = 1
  right : dot z w = 1
  lneg : -1 < dot x v ∧ dot x v < 0
  rneg : -1 < dot x w ∧ dot x w < 0

theorem Fork.flip (h : Fork x y z v w) : Fork x z y w v :=
  ⟨by rw [add_right_comm];exact h.balanced,h.right,h.left,h.rneg,h.lneg⟩

theorem Fork.last (h : Fork x y z v w) : z = -(x+y) := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h.balanced

theorem Fork.short {y' z' v' w' : Vec} (h : Fork x y z v w) (k : Fork x y' z' v' w')
    {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hrep : y' = a • x + b • y)
    (hs : dot y v' ≤ 1) (ht : dot z w' ≤ 1) : y = y' ∧ z = z' := by
  have hr : z' = (b-a-1) • x + b • z := by
    rw [h.last,k.last,hrep]
    apply Prod.ext <;> simp <;> ring
  have h₁ := k.left
  have h₂ := k.right
  rw [hrep,dot_add,dot_smul,dot_smul] at h₁
  rw [hr,dot_add,dot_smul,dot_smul] at h₂
  obtain ⟨rfl,rfl⟩ := coeff hb hb' k.lneg k.rneg.2 hs ht h₁ h₂
  simp [hrep,hr]

theorem Fork.same_side {y' z' v' w' : Vec} (h : Fork x y z v w)
    (k : Fork x y' z' v' w') {a b : ℝ} (hb : 0 ≤ b) (hr : y' = a • x + b • y)
    (hs : dot y v' ≤ 1) (ht : dot z w' ≤ 1)
    (hs' : dot y' v ≤ 1) (ht' : dot z' w ≤ 1) : y = y' ∧ z = z' := by
  rcases le_or_gt b 1 with hb'|hb'
  · exact h.short k hb hb' hr hs ht
  have h' : y = (-a / b) • x + b⁻¹ • y' := by
    have hbne : b ≠ 0 := by linarith
    rw [hr]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> field_simp <;> ring
  have h'' := k.short h (inv_nonneg.mpr hb) (inv_le_one_of_one_le₀ hb'.le) h' hs' ht'
  exact ⟨h''.1.symm,h''.2.symm⟩

theorem Fork.unique {y' z' v' w' : Vec} (h : Fork x y z v w) (k : Fork x y' z' v' w')
    (hdet : Lattice.det x y ≠ 0)
    (fwd : ∀ g ∈ ({y,z} : Set Vec), dot g v' ≤ 1 ∧ dot g w' ≤ 1)
    (rev : ∀ g ∈ ({y',z'} : Set Vec), dot g v ≤ 1 ∧ dot g w ≤ 1) :
    (y = y' ∧ z = z') ∨ (y = z' ∧ z = y') := by
  obtain ⟨a,b,ha⟩ := coordinates hdet y'
  obtain ⟨s₁,s₂⟩ := fwd y (by simp)
  obtain ⟨t₁,t₂⟩ := fwd z (by simp)
  obtain ⟨p₁,p₂⟩ := rev y' (by simp)
  obtain ⟨q₁,q₂⟩ := rev z' (by simp)
  rcases le_total 0 b with hb|hb
  · exact .inl (h.same_side k hb ha s₁ t₂ p₁ q₂)
  · have hz : z' = (-1-a) • x + (-b) • y := by
      rw [k.last,ha]
      apply Prod.ext <;> simp <;> ring
    exact .inr (h.same_side k.flip (neg_nonneg.mpr hb) hz s₂ t₁ q₁ p₂)

end Oct.Select
