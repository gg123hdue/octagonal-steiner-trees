import MarkedIndexPrice
import MarkedGauge

/-! In addition to the two terminal arrays, track the strictly convex
test distances, so that straight contact chords in a reduced disk lift
back to the original weak diagram. -/
set_option autoImplicit false
noncomputable section
namespace Oct.Marked
open Finset Oct.Motion Oct.Extremal Oct.MST
variable {V M J : Type} [DecidableEq V] {D B C : Complex V} {p : V → XY}
  {a : Option M → Label D} {b : Option M → Label B} {c : Option M → Label C}

structure Passage (D B : Complex V) (p : V → XY)
    (a : Option M → Label D) (b : Option M → Label B) : Prop extends Tracks D B p a b where
  smooth : ∀ i j, gauge D p (asPoint D (a i)) (asPoint D (a j)) ≤
      gauge B p (asPoint B (b i)) (asPoint B (b j))

namespace Passage

theorem refl (D : Complex V) (p : V → XY) (a : Option M → Label D) : Passage D D p a a :=
  ⟨Tracks.refl D p a,fun _ _ => le_rfl⟩

theorem trans (h : Passage D B p a b) (k : Passage B C p b c) : Passage D C p a c :=
  ⟨h.toTracks.trans k.toTracks,fun _ _ => (h.smooth _ _).trans (k.smooth _ _)⟩

theorem price [Fintype M] (h : Passage D B p a b) (g : Solid D (dev p)) (k : Solid B (dev p)) :
    plain D (stamp a) p ≤ plain B (stamp b) p := by
  classical
  exact index_price (bottle_ultra (g.wire_sym id)) (bottle_ultra (k.wire_sym id)) a b univ h.bottle

theorem via (g : Solid D (dev p)) (r : Label B → Label D)
    (short : ∀ i j, labelDist D (dev p) (r i) (r j) ≤ labelDist B (dev p) i j)
    (test : ∀ i j, gauge D p (asPoint D (r i)) (asPoint D (r j)) ≤
      gauge B p (asPoint B i) (asPoint B j))
    (zero : ∀ i, labelDist D (dev p) (a i) (r (b i)) = 0) : Passage D B p a b := by
  refine ⟨Tracks.back g r short zero,?_⟩
  intro i j
  have x := g.test_zero (u:=asPoint D (a i)) (v:=asPoint D (r (b i))) (zero i)
  have y := g.test_zero (u:=asPoint D (a j)) (v:=asPoint D (r (b j))) (zero j)
  have l := g.test.tri (asPoint _ (a i)) (asPoint _ (r (b i))) (asPoint _ (a j))
  have e := g.test.tri (asPoint _ (r (b i))) (asPoint _ (r (b j))) (asPoint _ (a j))
  rw [x,zero_add] at l
  rw [g.test.sym (asPoint _ (r (b j))) (asPoint _ (a j)),y,add_zero] at e
  exact l.trans (e.trans (test _ _))

theorem cover (h : Covers D B) (g : Solid B (dev p))
    (same : ∀ i, (a i).val = (b i).val) : Passage D B p a b := by
  refine ⟨Tracks.cover h g same,?_⟩
  intro i j
  have eq (i) : asPoint D (a i) = h.up (asPoint B (b i)) :=
    Subtype.ext (congrArg dirac (same i))
  rw [eq,eq]
  exact (h.short (f:=Rounded.ofPlane 0) ((g _ _).changeDev _)).2

theorem thread (w : Thread D B p) (a : Option M → Label D) :
    Passage D B p a (rename w.same.boundary.same ∘ a) := by
  refine ⟨Tracks.thread w a,fun i j => ?_⟩
  exact (w.same.metric (rail_rounded 0) (a i) (a j)).ge

variable [Fintype M] [Fintype J] {A : Tree M J} {s : ℝ} {l : M ⊕ J → ℝ}

theorem earned (h : Passage D B p a b) (g : Solid D (dev p)) (k : Solid B (dev p))
    (d : Earned A D a p s l) (f : ∃ u, Carried A B b p s l u) : Earned A B b p s l :=
  ⟨f,d.lo,d.hi,d.nonneg,d.one,d.value.trans (mul_le_mul_of_nonneg_left (h.price g k) alpha_pos.le)⟩

end Passage
end Oct.Marked
