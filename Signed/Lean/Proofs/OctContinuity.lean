import OctIsom
import OctSelect
import OctFinal
import Mathlib.Data.Fintype.Powerset
/-! Compactness of the marked comparison problem for each fixed label count.
Coordinates on unused ambient indices may be present. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Extremal
open Oct.Marked Oct.MST Oct.Smooth Filter Topology Metric Finset
open scoped Classical
abbrev Vec := ℝ × ℝ

variable {V : Type*} [DecidableEq V] {D : Complex V} {p : V → Plane}
def dev (x : V → Vec) (i : V) : Plane := ⟨x i⟩
def cost (D : Complex V) (s : Finset (Label D)) (x : V → Vec) :=
  markedS D (dev x) s
def charge (D : Complex V) (s : Finset (Label D)) (n : ℕ) (x : V → Vec) :=
  price (wire D (dev x) (Rounded.ofPlane n)) s

theorem joined (h : Polygon D) (x : V → Vec) :
    ConnectedMarks (panel D) (develop D (dev x)) (asPoint D) :=
  fun _ _ => h.joined _ _ _

theorem bounds (h : Polygon D) (s : Finset (Label D)) (n : ℕ) (x : V → Vec) :
    price (labelDist D (dev x)) s ≤ charge D s n x ∧
    charge D s n x ≤ kappa n * price (labelDist D (dev x)) s :=
  (joined h x).squeeze s n

theorem limit (h : Polygon D) (s : Finset (Label D)) (x : V → Vec) :
    Tendsto (fun n => charge D s n x) atTop (𝓝 (price (labelDist D (dev x)) s)) :=
  (joined h x).limit s


def nmark (D : Complex V) (s : Finset (Label D)) :=
  (s.image (asPoint D)).card

theorem cost_bound (h : Polygon D) (s : Finset (Label D)) (x y : V → Vec)
    {ε : ℝ} (he : 0 ≤ ε) (e : ∀ i, dist (dev x i) (dev y i) ≤ ε) :
    |cost D s y - cost D s x| ≤ ((2*nmark D s - 3 : ℕ):ℝ) * (2*D.card*ε) :=
  h.steiner_motion (p:=dev x) (p':=dev y) he (fun i _ => e i) (s.image (asPoint D))

variable [Fintype V]

omit [DecidableEq V] in
theorem dev_le (x y : V → Vec) (i : V) :
    dist (dev x i) (dev y i) ≤ 2 * dist x y := by
  have ha := dist_le_pi_dist x y i
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at ha
  rw [Plane.dist_def,Lattice.N]
  change max |(x i).1 - (y i).1| |(x i).2 - (y i).2| +
    Lattice.q * min |(x i).1 - (y i).1| |(x i).2 - (y i).2| ≤ _
  have h := min_le_max.trans ha
  have h' := mul_le_mul_of_nonneg_left h Lattice.q_nn
  linarith [mul_le_mul_of_nonneg_right Lattice.q_lt.le (dist_nonneg (x:=x) (y:=y))]

omit [DecidableEq V] in
theorem lip {F : (V → Vec) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, |F y - F x| ≤ C * dist x y) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K:=⟨C,hC⟩) (f:=F) ?_).continuous
  intro a b
  rw [Real.dist_eq,abs_sub_comm]
  exact h a b

theorem cost_cont (h : Polygon D) (s : Finset (Label D)) :
    Continuous (cost D s) := by
  apply lip (C:=((2*nmark D s-3:ℕ):ℝ)*(2*D.card*2)) (by positivity)
  intro x y
  rw [mul_assoc, mul_assoc _ (2:ℝ) (dist x y)]
  exact cost_bound h s x y (by positivity) (dev_le x y)

theorem charge_cont (h : Polygon D) (s : Finset (Label D)) (n : ℕ) :
    Continuous (charge D s n) := by
  have hk := kappa_pos n
  apply lip (C:=(s.card:ℝ)*(2*Fintype.card (Face D)*(kappa n*2))) (by positivity)
  intro x y
  let d (z : V → Vec) := Rounded.ofPlane n ∘ develop D (dev z)
  have H := ((joined h x).change (d x)).stable (d y)
    (ε:=kappa n*(2*dist x y)) (by positivity) (fun a => by
      rw [show dist (d x a) (d y a) =
        G n ((develop D (dev x) a).pt - (develop D (dev y) a).pt) from rfl]
      exact (G_le _ _).trans (mul_le_mul_of_nonneg_left
        (develop_motion (D:=D) (p:=dev x) (p':=dev y) (fun i _ => dev_le x y i) a) hk.le)) s
  simp only [← mul_assoc] at H ⊢
  exact H

end Oct.Extremal
