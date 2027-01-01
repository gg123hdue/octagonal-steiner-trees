import OctSmoothing
import OctPlane
import OctPrice
import MarkedPaths

/-! Comparisons for intrinsic marked lengths under a change of norm.
All labels, including inactive ones, participate in the bottleneck closure.
Paths are on the same abstract face complex at every smoothing index. -/
set_option autoImplicit false
noncomputable section
namespace Oct
open Oct.Lattice Smooth Filter Topology MST

structure Rounded (n : ℕ) where
  pt : ℝ × ℝ

namespace Rounded

theorem G_sub_comm (n) (x y : V) : G n (x-y) = G n (y-x) := by
  simpa using G_smul n (-1) (y-x)

instance (n : ℕ) : MetricSpace (Rounded n) where
  dist x y := G n (x.pt - y.pt)
  dist_self x := by simp [G_zero]
  dist_comm x y := G_sub_comm n x.pt y.pt
  dist_triangle x y z := by
    simpa using G_add_le n (x.pt-y.pt) (y.pt-z.pt)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ e
    change G n (x-y) = 0 at e
    by_cases h : x=y
    · rw [h]
    exact absurd e (G_pos n (sub_ne_zero.mpr h)).ne'

def ofPlane (n : ℕ) (x : Plane) : Rounded n := ⟨x.pt⟩
theorem dist_def (n : ℕ) (x y : Plane) :
    dist (ofPlane n x) (ofPlane n y) = G n (x.pt-y.pt) := rfl
end Rounded

namespace Marked
variable {X F I E D : Type*} [PseudoMetricSpace E] [PseudoMetricSpace D]
variable {f : F → Set X} {g : X → E} {a b : X} {l : List F} {c : ℝ}

theorem Route.rescale (p : Route f g a b l c) (d : X → D) {k : ℝ}
    (h : ∀ x y, dist (d x) (d y) ≤ k * dist (g x) (g y)) :
    ∃ c', Route f d a b l c' ∧ c' ≤ k * c := by
  induction p with
  | nil x => exact ⟨0, .nil x, by simp⟩
  | step i hx hy _ ih =>
    obtain ⟨c',p',hc⟩ := ih
    exact ⟨_, .step i hx hy p', by rw [mul_add]; exact add_le_add (h _ _) hc⟩

theorem Joined.rescale (p : Joined f g a b) (d : X → D) {k : ℝ} (hk : 0 < k)
    (h : ∀ x y, dist (d x) (d y) ≤ k * dist (g x) (g y)) :
    intrinsic f d a b ≤ k * intrinsic f g a b := by
  rw [mul_comm, ← div_le_iff₀ hk]
  apply p.lower
  intro l c q
  obtain ⟨c',q',hc⟩ := q.rescale d h
  rw [div_le_iff₀ hk, mul_comm]
  exact q'.bound.trans hc

def marksMetric (f : F → Set X) (g : X → E) (x : I → X) (i j : I) : ℝ :=
  intrinsic f g (x i) (x j)

variable {x : I → X}
def ConnectedMarks (f : F → Set X) (g : X → E) (x : I → X) :=
  ∀ i j, Joined f g (x i) (x j)

theorem ConnectedMarks.symm (hx : ConnectedMarks f g x) (i j : I) :
    marksMetric f g x i j = marksMetric f g x j i := (hx i j).comm

theorem ConnectedMarks.change (hx : ConnectedMarks f g x) (d : X → D) :
    ConnectedMarks f d x := fun i j => (hx i j).changeDev d

variable [DecidableEq I] {s : Finset I}

theorem ConnectedMarks.chord_price (hx : ConnectedMarks f g x) (s : Finset I) :
    price (fun i j => dist (g (x i)) (g (x j))) s ≤ price (marksMetric f g x) s := by
  simpa only [Finset.image_id] using
    (price_map (e:=fun i j => dist (g (x i)) (g (x j))) hx.symm
        (fun _ _ => dist_comm _ _) id (fun i j => (hx i j).chord) s)

variable [Finite I]

theorem ConnectedMarks.rescale (hx : ConnectedMarks f g x) (d : X → D)
    {k : ℝ} (hk : 0 < k) (h : ∀ a b, dist (d a) (d b) ≤ k * dist (g a) (g b))
    (s : Finset I) :
    price (marksMetric f d x) s ≤ k * price (marksMetric f g x) s := by
  have hd := hx.change d
  simpa using price_map_bound hx.symm hd.symm id hk.le (le_refl 0)
    (fun i j => by simpa [marksMetric] using (hx i j).rescale d hk h) s

theorem ConnectedMarks.stable [Fintype F] (hx : ConnectedMarks f g x) (d : X → E)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ a, dist (g a) (d a) ≤ ε) (s : Finset I) :
    |price (marksMetric f d x) s - price (marksMetric f g x) s| ≤
      s.card * (2 * Fintype.card F * ε) :=
  price_stable hx.symm (hx.change d).symm (by positivity) (fun i j => (hx i j).perturb d h) s

variable {z : X → Plane}

theorem ConnectedMarks.squeeze (hz : ConnectedMarks f z x) (s : Finset I) (n : ℕ) :
    price (marksMetric f z x) s ≤ price (marksMetric f (Rounded.ofPlane n ∘ z) x) s ∧
    price (marksMetric f (Rounded.ofPlane n ∘ z) x) s ≤ kappa n * price (marksMetric f z x) s := by
  refine ⟨?_, hz.rescale _ (kappa_pos n) (fun a b => G_le n ((z a).pt-(z b).pt)) s⟩
  have ht := (hz.change (Rounded.ofPlane n ∘ z)).rescale z zero_lt_one
    (fun a b => by rw [one_mul]; exact N_le_G n ((z a).pt-(z b).pt)) s
  rwa [one_mul] at ht

theorem ConnectedMarks.limit (hz : ConnectedMarks f z x) (s : Finset I) :
    Tendsto (fun n => price (marksMetric f (Rounded.ofPlane n ∘ z) x) s)
      atTop (𝓝 (price (marksMetric f z x) s)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun n => (hz.squeeze s n).1) (fun n => (hz.squeeze s n).2)
  simpa using kappa_one.mul_const (price (marksMetric f z x) s)

end Marked
end Oct
