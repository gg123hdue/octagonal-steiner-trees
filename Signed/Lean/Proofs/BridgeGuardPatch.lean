import BridgeCutNear
import MotionTiltMetric
import OctSample
import MotionGuard
/-! The limiting sector certificate: two intervening sites and their calibrated common chord. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.Bridge.Rooted
open Oct.Lattice
open Oct.Motion (Colour ray XY)
open Oct.Marked Oct.Smooth
open Oct.Extremal (dev cost plain plain_ultra)
open Oct.Arbor (anchors)
open scoped Classical


variable {M J : Type} {T : Topology M J} {τ : Colour ≃ Colour}
  {e f : M ⊕ J} {j : J} {x y : Node M J} {m n : Option M}
  {u v w : Limb M J}

variable {V : Type} [DecidableEq V] {A : Motion.Mesh V} {a : Option M ↪ V}
  {p : V → XY} {t : ℝ} {l : M ⊕ J → ℝ} {g : Node M J → A.Pt}

structure SectorPatch (T : Topology M J) (A : Motion.Mesh V)
    (p : V → XY) (t : ℝ) (l : M ⊕ J → ℝ) (g : Node M J → A.Pt)
    (j : J) (u v : Limb M J) where
  eps : ℝ
  x : A.Pt
  y : A.Pt
  pos : 0 < eps
  left : eps < l u.key
  right : eps < l v.key
  px : A.coords p x - A.coords p (g (joint j)) =
    eps • ((-T.sgn (.inr j)) • ray t (T.colour u.key))
  py : A.coords p y - A.coords p (g (joint j)) =
    eps • ((-T.sgn (.inr j)) • ray t (T.colour v.key))
  ax : A.rho 0 p (g (joint j)) x + A.rho 0 p x (g u.root) = A.rho 0 p (g (joint j)) (g u.root)
  ay : A.rho 0 p (g (joint j)) y + A.rho 0 p y (g v.root) = A.rho 0 p (g (joint j)) (g v.root)
  chord : A.rho 0 p x y = G 0 (A.coords p x - A.coords p y)

end Oct.Bridge.Rooted
