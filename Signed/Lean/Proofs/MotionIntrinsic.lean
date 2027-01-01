import MotionContact
import MarkedPositive

/-! A concrete polygon in barycentric coordinates. Smooth intrinsic
metrics are computed by finite face itineraries in the abstract disk.
The octagonal metric supplies separation, and the number of abstract
faces controls continuity uniformly in the path endpoints. -/

set_option autoImplicit false
noncomputable section
open Filter Oct.Marked Oct.Smooth
open scoped Topology
namespace Oct.Motion

structure Mesh (V : Type) [DecidableEq V] where
  faces : Complex V
  polygon : Polygon faces
  full : ∀ i : V, i ∈ vertices faces

namespace Mesh

variable {V : Type} [DecidableEq V] (T : Mesh V)

abbrev Pt := Point T.faces
abbrev idx (i : V) : Label T.faces := ⟨i,T.full i⟩
abbrev atLabel (i : V) := asPoint T.faces (T.idx i)
abbrev placement (p : V → XY) : V → Plane := fun i => ⟨p i⟩
abbrev coords (p : V → XY) (x : T.Pt) : XY := (develop T.faces (placement p) x).pt
abbrev smooth (n : ℕ) (p : V → XY) (x : T.Pt) :=
  Oct.Rounded.ofPlane n (develop T.faces (placement p) x)
abbrev rho (n : ℕ) (p : V → XY) := intrinsic (panel T.faces) (T.smooth n p)
abbrev delta (n : ℕ) (p : V → XY) (i j : V) := T.rho n p (T.atLabel i) (T.atLabel j)

theorem at_inj : Function.Injective T.atLabel := by
  intro i j h
  have k : dirac i i = dirac j i := congrArg (fun z : T.Pt => z.val i) h
  by_contra e
  simp [dirac,e] at k

@[simp] theorem at_coords (p : V → XY) (i : V) : T.coords p (T.atLabel i) = p i := by
  simp [coords,atLabel,placement,idx]

theorem coords_cont (p : V → XY) : Continuous (T.coords p) :=
  (continuous_finsetSum _ (fun i _ => (continuous_apply i).smul
    (continuous_const (y := p i)))).comp continuous_subtypeVal

theorem smooth_cont (n : ℕ) (p : V → XY) : Continuous (T.smooth n p) := by
  have hc : Continuous (Oct.Rounded.ofPlane n) := by
    apply LipschitzWith.continuous (K := ⟨kappa n,(kappa_pos n).le⟩)
    exact LipschitzWith.of_dist_le_mul (fun x y => G_le n (x.pt - y.pt))
  exact hc.comp (continuous_develop _ _)

theorem reaches (n : ℕ) (p : V → XY) (x y : T.Pt) :
    Joined (panel T.faces) (T.smooth n p) x y :=
  (T.polygon.joined (placement p) x y).changeDev _

theorem rho_cont (n : ℕ) (p : V → XY) (x : T.Pt) :
    Continuous (T.rho n p x) :=
  (continuous_intrinsic closed_panel panel_cover (T.smooth_cont n p)
    (T.reaches n p)).comp (continuous_const.prodMk continuous_id)

theorem rho_attains (n : ℕ) (p : V → XY) (x y : T.Pt) :
    ∃ l : List (Face T.faces), l.Nodup ∧
      Route (panel T.faces) (T.smooth n p) x y l (T.rho n p x y) :=
  (T.reaches n p x y).attained closed_panel (T.smooth_cont n p)

theorem rho_zero (n : ℕ) (p : V → XY) (hp : Positive T.faces (placement p)) (x y : T.Pt) :
    T.rho n p x y = 0 ↔ x = y := by
  constructor
  · intro h
    have low := (T.reaches n p x y).rescale (develop T.faces (placement p))
      zero_lt_one (fun a b => by rw [one_mul]; exact N_le_G n (T.coords p a - T.coords p b))
    change pathDist T.faces (placement p) x y ≤ 1 * T.rho n p x y at low
    rw [h, one_mul] at low
    exact (T.polygon.dist_zero hp x y).mp
      (le_antisymm low (T.polygon.joined (placement p) x y).nonneg)
  · rintro rfl
    exact le_antisymm (Route.nil (face := panel T.faces) (dev := T.smooth n p) x).bound
      (T.reaches n p x x).nonneg

theorem rho_lower (n : ℕ) (p : V → XY) (x y : T.Pt) :
    G n (T.coords p x - T.coords p y) ≤ T.rho n p x y := (T.reaches n p x y).chord

theorem on_panel (n : ℕ) (p : V → XY) {x y : T.Pt} {f : Face T.faces}
    (hx : x ∈ panel T.faces f) (hy : y ∈ panel T.faces f) :
    T.rho n p x y = G n (T.coords p x - T.coords p y) :=
  intrinsic_same_face f hx hy

theorem perturb (n : ℕ) (p p' : V → XY) (x y : T.Pt) {r : ℝ}
    (h : ∀ i, dist (placement p i) (placement p' i) ≤ r) :
    |T.rho n p' x y - T.rho n p x y| ≤
      2 * Fintype.card (Face T.faces) * (kappa n*r) := by
  apply (T.reaches n p x y).perturb
  intro z
  exact (G_le n (T.coords p z - T.coords p' z)).trans
    (mul_le_mul_of_nonneg_left (develop_motion (p := placement p)
      (p' := placement p') (fun i _ => h i) z) (kappa_pos n).le)

theorem delta_cont [Fintype V] (n : ℕ) (p : V → XY) (i j : V) :
    ContinuousAt (fun q => T.delta n q i j) p := by
  have hc : ContinuousAt (fun q => dist (placement p) (placement q)) p :=
    continuousAt_const.dist
      (continuous_pi (fun k => continuous_plane_mk.comp (continuous_apply k))).continuousAt
  have hz : Tendsto (fun q => 2 * (Fintype.card (Face T.faces) : ℝ) *
      (kappa n * dist (placement p) (placement q))) (𝓝 p) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul hc.tendsto (a := kappa n))
      (a := 2 * (Fintype.card (Face T.faces) : ℝ))
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with q hq
  rw [Real.dist_eq]
  exact (T.perturb n p q _ _ (fun k => dist_le_pi_dist _ _ k)).trans_lt hq

end Mesh
end Oct.Motion
