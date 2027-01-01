import OctUniqueness
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differential support and the local two-arm test at a smooth Steiner junction. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Select
open Oct.Pressure Oct.Smooth Filter Topology

def grad (n : ℕ) (x : Vec) : Vec :=
  (fderiv ℝ (G n) x (1,0), fderiv ℝ (G n) x (0,1))

theorem grad_dot (n : ℕ) (x u : Vec) :
    dot (grad n x) u = fderiv ℝ (G n) x u := by
  have h : u = u.1 • ((1,0) : Vec) + u.2 • ((0,1) : Vec) := by simp
  simpa only [grad,dot,map_add,map_smul,smul_eq_mul,mul_comm] using congrArg (fderiv ℝ (G n) x) h.symm

variable {x y z : Vec} {n : ℕ}

theorem right_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (eq : f 0 = g 0) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ g t) : a ≤ b := by
  apply le_of_tendsto_of_tendsto
    (hf.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _))
    (hg.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [h,self_mem_nhdsWithin] with t ht hp
  simp only [zero_add,smul_eq_mul, eq]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (inv_nonneg.mpr (show 0 < t from hp).le)

theorem line (a b : ℝ) : HasDerivAt (fun t : ℝ => a+t*b) b 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)

theorem along (n : ℕ) (hx : x ≠ 0) (u : Vec) :
    HasDerivAt (fun t : ℝ => G n (x+t • u)) (dot (grad n x) u) 0 := by
  rw [grad_dot]
  have h : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  exact (differentiable n hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

theorem grad_le (n : ℕ) (hx : x ≠ 0) (y : Vec) : dot (grad n x) y ≤ G n y := by
  apply right_le (along n hx y) (line (G n x) (G n y)) (by simp)
  filter_upwards [self_mem_nhdsWithin] with t hp
  have h := G_add_le n x (t • y)
  rwa [G_smul,abs_of_pos (show 0 < t from hp)] at h

theorem grad_eq (n : ℕ) (hx : x ≠ 0) : dot (grad n x) x = G n x := by
  refine le_antisymm (grad_le n hx _) ?_
  apply right_le (line (G n x) (G n x)) (along n hx x) (by simp)
  filter_upwards [self_mem_nhdsWithin] with t hp
  have hp' : 0 < t := hp
  have he : x+t • x = ((1:ℝ)+t) • x := by rw [add_smul,one_smul]
  rw [he,G_smul,abs_of_pos (by positivity),add_mul,one_mul]

theorem support_le (n : ℕ) (hx : x ≠ 0) {f : Vec}
    (hf : dot f x = G n x) (ht : ∀ u, dot f u ≤ G n u) (u : Vec) :
    dot f u ≤ dot (grad n x) u := by
  apply right_le (line (dot f x) (dot f u)) (along n hx u) (by simp [hf])
  exact Eventually.of_forall fun t => by
    simpa [dot_add',dot_smul'] using ht (x+t • u)

theorem grad_unique (n : ℕ) (hx : x ≠ 0) {f : Vec}
    (hf : dot f x = G n x) (ht : ∀ u, dot f u ≤ G n u) :
    f = grad n x := by
  apply Prod.ext
  · have a := support_le n hx hf ht (1,0)
    have b := support_le n hx hf ht (-1,0)
    simp [dot] at a b
    linarith
  · have a := support_le n hx hf ht (0,1)
    have b := support_le n hx hf ht (0,-1)
    simp [dot] at a b
    linarith


theorem away (n : ℕ) (hx : x ≠ 0) (u : Vec) :
    HasDerivAt (fun t : ℝ => G n (x-t • u)) (-dot (grad n x) u) 0 := by
  have h : dot (grad n x) (-u) = -dot (grad n x) u := by
    simp [dot]; ring
  simpa [h,sub_eq_add_neg] using along n hx (-u)

/-- A competitor joining two tips first at t • (y + s • x), paying for
the return segment. Such motions stay in the incident half-plane. -/
def Two (n : ℕ) (x y : Vec) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ᶠ t in 𝓝[>] (0:ℝ),
    let z := y+s • x
    G n x + G n y ≤ G n (x-t • z) + G n (y-t • z) + G n (t • z)

theorem Two.bound (h : Two n x y) (hx : x ≠ 0) (hy : y ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    dot (grad n x) (y+s • x) + dot (grad n y) (y+s • x) ≤ G n (y+s • x) := by
  let z := y+s • x
  have hb := ((away n hx z).add (away n hy z)).add (line 0 (G n z))
  have h' : 0 ≤ (-dot (grad n x) z + -dot (grad n y) z) + G n z := by
    apply right_le (line (G n x+G n y) 0) hb (by simp)
    filter_upwards [h s hs,self_mem_nhdsWithin] with t ht hp
    simpa only [G_smul,abs_of_pos (show 0 < t from hp),z,Pi.add_apply,zero_add,mul_zero,add_zero] using ht
  change dot _ z + dot _ z ≤ G _ z
  linarith

theorem Two.obtuse (h : Two n x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    dot (grad n x) y < 0 := by
  by_contra! hn
  have h' : G n x + dot (grad n y) x ≤ dot (grad n y) x := by
    apply right_le (line (G n y) (G n x + dot (grad n y) x)) (along n hy x) (by simp)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have e := h.bound hx hy (show 0 < s from hs).le
    rw [dot_add',dot_add',dot_smul',dot_smul',grad_eq n hx,grad_eq n hy] at e
    linarith
  linarith [G_pos n hx]


/-- A free displacement of the junction in every direction. -/
def Three (n : ℕ) (x y z : Vec) : Prop :=
  ∀ d : Vec, ∀ᶠ t in 𝓝[>] (0:ℝ),
    G n x + G n y + G n z ≤ G n (x-t • d) + G n (y-t • d) + G n (z-t • d)

theorem Three.balance (h : Three n x y z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    grad n x + grad n y + grad n z = 0 := by
  have hn (d : Vec) : dot (grad n x + grad n y + grad n z) d ≤ 0 := by
    have h' := ((away n hx d).add (away n hy d)).add (away n hz d)
    have hb : 0 ≤ -dot (grad n x) d + -dot (grad n y) d + -dot (grad n z) d := by
      apply right_le (line (G n x+G n y+G n z) 0) h' (by simp)
      simpa using h d
    rw [dot_add,dot_add]
    linarith
  have he (p : Vec) (hp : ∀ d, dot p d ≤ 0) : p = 0 := by
    have h' := hp p
    unfold dot at h'
    apply Prod.ext <;> simp <;> nlinarith
  exact he _ hn

end Oct.Select
