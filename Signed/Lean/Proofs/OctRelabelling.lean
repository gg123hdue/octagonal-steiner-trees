import MotionTiltBudget
import OctIsom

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

structure Renamed (T : Mesh V) (a : Option M ↪ V) (p : V → XY)
    (U : Mesh W) (b : Option M ↪ W) (q : W → XY)
    extends IsoDisk T.faces U.faces (dev p) (dev q) where
  rename : ∀ i, toW (a i) = b i

namespace Renamed
variable (e : Renamed T a p U b q)
include e

theorem atLeaf (i : Option M) :
    e.point (T.atLabel (a i)) = U.atLabel (b i) := by
  rw [←e.rename]
  exact e.point_lab (T.idx (a i))

theorem pos (i : Option M) : q (b i) = p (a i) := by
  rw [←e.rename]
  exact congrArg Plane.pt (e.place _ (T.full (a i)))

theorem ident (i : Option M) : e.label (T.idx (a i)) = U.idx (b i) :=
  Subtype.ext (e.rename i)

theorem distance (i j : Option M) :
    base U q (b i) (b j) = base T p (a i) (a j) := by
  have h := e.wire_eq T.polygon id (T.idx (a i)) (T.idx (a j))
  rw [e.ident i,e.ident j] at h
  exact h

theorem bott (i j : Option M) :
    bottle (base U q) (b i) (b j) = bottle (base T p) (a i) (a j) := by
  have first : ∀ x y, base U q (e.toW x) (e.toW y) ≤ base T p x y :=
    fun x y => (e.wire_eq T.polygon id (T.idx x) (T.idx y)).le
  have back : ∀ x y, base T p (e.toV x) (e.toV y) ≤ base U q x y :=
    fun x y => (e.rev.wire_eq U.polygon id (U.idx x) (U.idx y)).le
  refine le_antisymm ?_ ?_
  · rw [←e.rename i,←e.rename j]
    exact bott_map e.toW first _ _
  · have h := bott_map e.toV back (b i) (b j)
    rw [←e.rename i,←e.rename j,e.left _ (T.full _),e.left _ (T.full _),e.rename,e.rename] at h
    exact h

variable [Fintype M] [Fintype J]

theorem marked : (anchors T a).image e.label = anchors U b := by
  simp only [anchors,endsAt,image_image]
  exact congrArg (Finset.image · univ) (funext e.ident)

theorem bill :
    plain U.faces (anchors U b) q = plain T.faces (anchors T a) p := by
  rw [←e.marked]
  exact e.price_eq T.polygon id _

theorem frozen (h : Frozen A T a p s l Y) :
    Frozen A U b q s l (e.point ∘ Y) := by
  refine ⟨⟨?_,?_,?_,?_⟩,h.lo,h.hi,h.nonneg,h.one,e.valid h.valid,?_⟩
  · exact (congrArg e.point h.root).trans (e.atLeaf none)
  · intro m
    exact (congrArg e.point (h.mark m)).trans (e.atLeaf (some m))
  · intro i
    exact (congrArg Plane.pt (e.develop_point (Y i))).trans (h.coords i)
  · intro r
    exact (e.metric T.polygon (Rounded.ofPlane 0) _ _).trans (h.chord r)
  · intro j
    have eq : p (e.toV j) = q j := congrArg Plane.pt (e.rev.place j (U.full j))
    rw [←eq]
    exact h.cap _

end Renamed

end Oct.FixedType
