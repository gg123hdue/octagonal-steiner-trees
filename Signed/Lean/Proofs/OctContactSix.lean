import OctSiteSix
import MotionIntrinsicBonus
import OctLatticeNineContacts

/-! Fixed coloured trees on weak octagonal disks. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Oct.FixedType
open Oct.Marked Oct.Motion Oct.Bridge.Rooted Oct.MST Oct.Extremal Oct.Arbor
open Oct.Motion.Tilt Finset
open scoped Classical

variable {M J V W : Type} [DecidableEq V] [DecidableEq W]
  {T : Mesh V} {U : Mesh W} {a : Option M ↪ V} {b : Option M ↪ W}
  {A : Tree M J} {p : V → XY} {q : W → XY} {s : ℝ} {l : M ⊕ J → ℝ}
  {Y : Node M J → T.Pt}

variable [Fintype M] [DecidableEq M] [Fintype J]

theorem Gauge.intrinsic_support (i j : Option M) :
    (Gauge.intrinsic i j).Supports A :=
  fun _ T n z _ h => z.intrinsic_bonus T n i j h

variable [Fintype V]

/-- Every developed contact is also intrinsic, including in the original
normalized weak mesh. No genericity or triangulation assumption. -/
theorem exact_contact (many : 2 ≤ Fintype.card M) (small : Fintype.card M ≤ 5)
    (f : Frozen A T a p s l Y) (h : 1 ≤ alpha * plain T.faces (anchors T a) p)
    (i j : Option M) (touch : Lattice.N (p (a i) - p (a j)) = (factor M)⁻¹) :
    base T p (a i) (a j) = (factor M)⁻¹ := by
  exact Lattice.Assembly.fixed_intrinsic (A:=A) (T:=T) (a:=a) (p:=p) (s:=s) (l:=l) (Y:=Y)
    (tidy_of_small (A:=A) many small) many small f h i j
    (Gauge.intrinsic_support (A:=A) i j) touch

end Oct.FixedType